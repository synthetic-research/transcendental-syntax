import Experiments.LocalisedStellar.StarPartitions

/-!
# The localised stellar model: the normal forms of tests

The shapes into which the tests and the members of a formula can be put, in the localised stellar
model ((V0) in #58, C3), and the tree of the union of a member and a test. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it provides.** At a leaf `ℓ` of `C` at `w`, the member sign is `leafSign C w ℓ` (`+` at a
leaf of `Xᵢ`, `−` at a leaf of `Xᵢ^⊥`) and the test sign is its opposite; a ray of a test with the
member sign, or of a member with the test sign, is *of the wrong sign*.
- One extra ray. `addRay R k x` is `R` with the ray `x` appended to its star `k`. When no ray of
  the frame `addRay W k x ⊎ T` is dual to `x` (`AddedRayUnlinked`), the frame has the links of
  `W ⊎ T` (`AddedRayUnlinked.linkedRefs`, `.atMostOnePartner`, `.dependencyAcyclic`,
  `.linksSolvedBySubstitutions`). So let `W` be a twin of a generic side `G`, both orthogonal to
  a test side `Y`, and `W` pairwise unifiable against `Y`: `W` with a ray `!σℓ ℓ(q)` appended
  stays orthogonal to `Y` when `q` unifies neither with `W`'s ray at `ℓ` nor with a ray of `Y` of
  the sign `σ ℓ` there (`orthogonal_addRay`). It stays in `𝒰ᵒ` (`universe_addRay`), and in `Z^⊥`
  with `W` and `G` when every element of `Z` is such a test side with no ray of the sign `σ ℓ` at
  `ℓ` (`addRay_mem_neg`).
- Forcing: no ray of the wrong sign. A test side orthogonal, for each of two distinct ground
  payloads, to a generic side and to its payload change with that payload at `ℓ`, and to every
  such change extended by a ray `!σℓ ℓ(q')` with `q'` ground, plain and another payload, has no
  ray of the member sign at `ℓ` (`no_wrongSign_ray`): such a ray would be the only partner of an
  extension's new ray, and their link would close a cycle (`not_orthogonal_addRay_wrongSign`).
- Ground payloads at the negative leaves. At a leaf `ℓ` of `C` with the literal `Xᵢ^⊥`
  (`NegAtomAt`), every ground plain payload `i·c` is carried by a witness of `C`'s interface
  (`exists_formulaWitness_negAtomAt`), so by a payload change of a generic member
  (`exists_payloadChange_negAtomAt`).
- The sign normal form (`SignNormalForm`). For every formula `C`, at a positive leaf its members
  and at a negative leaf its tests carry no negative ray (`NoNegativeRayAt`), and so for `C^⊥`
  (`signNormalForm_and_dual`): the atoms and the `⊗` step by forcing (`signNormalForm_atom`,
  `SignNormalForm.tensor`, through `noNegativeRayAt_tests_of_eq_neg`), the `⅋` step by duality
  (`SignNormalForm.dual`). So a test's ray and a member's ray of the wrong signs never meet at a
  leaf (`no_wrongSign_pair`).
- Right-sign pairs unify. A test's ray at a leaf unifies with every payload that the leaf's
  literal admits for its members (`unifiable_of_literalAt`); so a test's ray of the test sign and a
  member's ray of the member sign at one leaf unify (`unifiable_rightSign_pair`).
- The tree of a member–test union. A member `M` of `C` is a test of `C^⊥` (`member_facts`), and
  with a test `T` of `C` it makes a site-matched union `M ⊎ T` (`member_test_links`,
  `member_test_siteMatched`), whose link graph is a tree containing every star
  (`member_test_tree`): it is acyclic, and every star reaches every star. The star partitions of
  `T` and `M` lie in `W(C)^⊥` and `W(C^⊥)^⊥`, the main library's partition theorem
  (`SitePartition.partition_tree`) makes them a tree, and the tree comes down to `M ⊎ T`.

**Why it is here.** These are the research probes' normal forms of tests, kept for the completeness
results of `LocalisedStellar.BalancedCompleteness`. Balanced completeness (`completeness_balanced`)
uses the forcing, the payload changes at the negative leaves and their extensions, the sign normal
form and `member_facts`, through `no_negativeRay_at_atom` (the research probe's `no_neg_at_pos`).
The unbalanced counterexample `negLeavesLinking_mem_sequent` (the probe's `osequent_Cnn`) uses the
sign normal form, the unlinked extra ray and `member_test_tree`, to show that the untyped vehicle
passes every test. `member_test_tree` (the probe's `tree_glue`) is in the promotion for
that counterexample alone: `completeness_balanced` does not use it (#58
issuecomment-7107526399).

**The key bound.** The main library's incidence constellation puts the ray of a site `ℓ` at the
position `ℓ.key`, below a bound `N`. `member_facts` and `member_test_siteMatched` keep `ℓ.key < N`
explicit, for an `N` bounding the keys of `C`'s sites, as `SiteMatched` and
`tests_starPartition_orth` do: below the keys a ray has no position and its link is lost
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`, which the model's
modules do not import). `member_test_tree` takes `N` from `SitePartition.keys_bounded`, so it has
none in its statement.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, read through
  one substitution per star: one class on a solved tree
  (`singleClass_of_solvedTreeBySubstitutions`), and from one class with at most one partner and
  links solved by one substitution per star, connectivity and no cycle
  (`RawConstellation.AtMostOnePartner`'s
  `linkReach_of_singleClass_of_linksSolvedBySubstitutions` and
  `dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions`); a link of an acyclic graph
  whose ends are connected without it cannot exist
  (`DependencyAcyclic.not_linkReach_of_omitted_link`).
- Item 2 [H4]: site rays and their links (`dual_siteRay_iff`, `dual_located`), through the frames
  of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality, of the extended members.
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula, in the
  members and tests of each formula, their duality (`interp_dual`, `tests_dual`) and the
  interfaces of `LocalisedStellar.FormulaInterfaces`; relocation is not used.
Items 3, 9 and 10 (the selection, the sequents and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probes, under new names,
with two changes of form, both adopted earlier in the promotion.
- A ground term is the library's structural `Term.Ground`, not the probes'
  `Ground g := ∀ θ, Term.subst θ g = g` (as in `LocalisedStellar.TestFrames`). The two agree on
  every term of the model's signature (`ground_iff_forall_subst_eq`), so the eight statements that
  mention them (`groundPlainPart_of_ground`, `ground_subst`, `not_orthogonal_addRay_wrongSign`,
  `no_wrongSign_ray`, `not_unifiable_of_ground`, `exists_formulaWitness_negAtomAt`,
  `exists_payloadChange_negAtomAt`, `exists_ground_eq_dot_indexTerm`) change form, not content.
- The renaming of variables is the library's structural `Term.rename`, not the probes'
  `ren f t := Term.subst (fun x => .var (f x)) t`: directly in `exists_formulaWitness_literalAt`,
  and in it and `exists_formulaWitness_negAtomAt` through the witness family `FormulaWitness`,
  whose joins rename by it (`LocalisedStellar.Interface`, `LocalisedStellar.FormulaInterfaces`).
  The two agree on every term (`Term.rename_eq_subst`), so these change form, not content.
Four declarations of the probe are not repeated, the library having them: its `starSize` is
`LocalisedStellar.Interface`'s `starSize`, the same definition with its two arguments named
otherwise; its `gs_subst` is `subst_groundPlainPart` of `LocalisedStellar.FormulaInterfaces`,
reversed; its `ren_ren` and `ren_id'` are `Term.rename_comp` and `Term.rename_id` in the form
above. The other changes are in proofs only:
- the probes' lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`, `ProofStructure.rayRef_even`, `rayRef_odd`,
  `RawConstellation.isSome_of_rayRef`), and their union of two members of the universe at apart
  sites to #367's `Universe.union`, with its arguments in another order;
- one class on a solved tree, with its finiteness of classes, comes from the library
  (`singleClass_of_solvedTreeBySubstitutions`, `RawConstellation.SingleClass.finiteClasses`), not
  from the probes' `tree_singleClass`; the probes' `acyclic_of_singleClassS`, `noLinks_facts`,
  `subst_var_self` and `bool_ne_not` give way to the library's
  (`RawConstellation.AtMostOnePartner`'s
  `dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions`,
  `RawConstellation.linearConstellations_of_noLink`, `Term.subst_var`, `Bool.eq_not_self`), and
  the probes' `allReach`, `cut_edge` and `reach_mono` are used under their library names (item 1,
  `RawConstellation.LinkReach.mono_linked`);
- the probes' partition module is the main library's `SitePartition` (#364), under its names
  (`partition_tree`, `keys_bounded`, `sites_dual`, `formulaSites_nonempty`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed
(not its Def 6.1, Def 6.13 or Thm 6.14), and no equivalence with ES2022's semantics is claimed.
The normal forms are necessary conditions on tests and members, not a characterisation: it is not
claimed that a constellation in normal form is a test. `member_test_tree` gives a tree, acyclic
and connected; one class of `M ⊎ T`, and the joint solvability of every test–member pair (the
probe's `jointlySolved_all`), are not stated here.

**Not here.** Completeness, in `LocalisedStellar.Completeness`, and balanced completeness and the
unbalanced counterexample, which use this module, in `LocalisedStellar.BalancedCompleteness`. Nor
the sections I–K of the research probe `Probe/V0Contraction.lean` (the wires between two test sides
and their contraction, `wire_glue`; identity given joint solvability, `identity_osequent`;
`contraction_needs_identification`), nor the partition route to identity (`jointlySolved_all`,
`identity_osequent_all`), which stay on the research branch (#58 issuecomment-7106987712).
Statements of the research probes `Probe/V0Contraction.lean` (its sections A–H) and
`Probe/V0Partitions.lean` (its section E), but for the lemmas of theirs that the main library and
the model's earlier modules already have (branch `research/c3-v0-completeness`, unchanged), under
the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Orth Wit Dom partition_tree)

/-! ## One extra ray -/

section AddRay

/-- **`R` with the ray `x` appended to its star `k`** (nothing changes if `k` does not occur). -/
def addRay (R : RawConstellation signature) (k : Nat) (x : Term signature) :
    RawConstellation signature :=
  fun j => if j = k then (R j).map fun s =>
    ⟨s.1 + 1, fun i => if h : i.val < s.1 then s.2 ⟨i.val, h⟩ else x⟩ else R j

variable {R : RawConstellation signature} {k : Nat} {x : Term signature}

theorem isSome_addRay (j : Nat) : ((addRay R k x) j).isSome = (R j).isSome := by
  unfold addRay
  split
  · cases R j <;> rfl
  · rfl

theorem rayRef_addRay_of_ne {j : Nat} (hj : j ≠ k) (p : Nat) :
    (addRay R k x).rayRef j p = R.rayRef j p := by
  unfold RawConstellation.rayRef addRay
  simp only [hj, ↓reduceIte]

/-- **The appended ray** sits at the position `starSize R k`, after the star's own rays. -/
theorem rayRef_addRay_starSize (hk : (R k).isSome) :
    (addRay R k x).rayRef k (starSize R k) = some x := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  unfold RawConstellation.rayRef addRay starSize
  simp only [↓reduceIte, hs, Option.map_some]
  simp

theorem rayRef_addRay_of_rayRef {j p : Nat} {y : Term signature} (h : R.rayRef j p = some y) :
    (addRay R k x).rayRef j p = some y := by
  by_cases hj : j = k
  · subst hj
    unfold RawConstellation.rayRef at h ⊢
    unfold addRay
    simp only [↓reduceIte]
    cases hs : R j with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only [Option.map_some]
      by_cases hp : p < s.1
      · simp only [hp, ↓reduceDIte] at h
        simp only [show p < s.1 + 1 by omega, hp, ↓reduceDIte]
        exact h
      · simp only [hp, ↓reduceDIte] at h
        cases h
  · rw [rayRef_addRay_of_ne hj]; exact h

/-- **Every ray of `addRay R k x`** is a ray of `R`, or the appended ray. -/
theorem rayRef_addRay {j p : Nat} {y : Term signature} (h : (addRay R k x).rayRef j p = some y) :
    R.rayRef j p = some y ∨ (j = k ∧ p = starSize R k ∧ (R k).isSome ∧ y = x) := by
  by_cases hj : j = k
  · subst hj
    unfold RawConstellation.rayRef at h ⊢
    unfold addRay at h
    simp only [↓reduceIte] at h
    unfold starSize
    cases hs : R j with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only [Option.map_some] at h
      by_cases hp : p < s.1
      · simp only [show p < s.1 + 1 by omega, hp, ↓reduceDIte] at h
        left
        simp only [hp, ↓reduceDIte]
        exact h
      · by_cases hp' : p < s.1 + 1
        · simp only [hp', hp, ↓reduceDIte] at h
          right
          exact ⟨rfl, show p = s.1 by omega, rfl, (Option.some.inj h).symm⟩
        · simp only [hp', ↓reduceDIte] at h
          cases h
  · rw [rayRef_addRay_of_ne hj] at h; exact .inl h

/-- **No ray of `R` at the position `starSize R k`** of its star `k`. -/
theorem rayRef_starSize : R.rayRef k (starSize R k) = none := by
  unfold RawConstellation.rayRef starSize
  cases R k with
  | none => rfl
  | some s => simp

/-- **Appending to an even star commutes with the union.** -/
theorem addRay_disjointUnion_even (A B : RawConstellation signature) (k : Nat)
    (x : Term signature) :
    addRay (A.disjointUnion B) (2 * k) x = (addRay A k x).disjointUnion B := by
  funext n
  unfold addRay RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    by_cases e : n = 2 * k
    · subst e
      simp [show 2 * k / 2 = k by omega]
    · have : n / 2 ≠ k := fun h => e (by omega)
      simp [e, this]
  · have : n ≠ 2 * k := by omega
    simp [hn, this]

/-- **Appending to an odd star commutes with the union.** -/
theorem addRay_disjointUnion_odd (A B : RawConstellation signature) (k : Nat)
    (x : Term signature) :
    addRay (A.disjointUnion B) (2 * k + 1) x = A.disjointUnion (addRay B k x) := by
  funext n
  unfold addRay RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · have : n ≠ 2 * k + 1 := by omega
    simp [hn, this]
  · simp only [hn, ↓reduceIte]
    by_cases e : n = 2 * k + 1
    · subst e
      simp [show (2 * k + 1) / 2 = k by omega]
    · have : n / 2 ≠ k := fun h => e (by omega)
      simp [e, this]

end AddRay

/-! ## An unlinked extra ray changes nothing -/

section Free

variable {W T : RawConstellation signature} {k : Nat} {x : Term signature}

/-- **Every ray of the frame `addRay W k x ⊎ T`** is a ray of `W ⊎ T`, or the appended ray. -/
theorem rayRef_frame_addRay {n p : Nat} {y : Term signature}
    (h : (frame (addRay W k x) T).rayRef n p = some y) :
    (frame W T).rayRef n p = some y ∨
      (n = 2 * k ∧ p = starSize W k ∧ (W k).isSome ∧ y = x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h ⊢
    rcases rayRef_addRay h with h | ⟨e1, e2, e3, e4⟩
    · exact .inl h
    · exact .inr ⟨by omega, e2, e3, e4⟩
  · simp only [hn, ↓reduceIte] at h ⊢
    exact .inl h

theorem rayRef_frame_addRay_of_rayRef {n p : Nat} {y : Term signature}
    (h : (frame W T).rayRef n p = some y) :
    (frame (addRay W k x) T).rayRef n p = some y := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h ⊢
    exact rayRef_addRay_of_rayRef h
  · simp only [hn, ↓reduceIte] at h ⊢
    exact h

theorem rayRef_frame_addRay_starSize (hk : (W k).isSome) :
    (frame (addRay W k x) T).rayRef (2 * k) (starSize W k) = some x :=
  ProofStructure.rayRef_even (rayRef_addRay_starSize hk)

theorem rayRef_frame_starSize : (frame W T).rayRef (2 * k) (starSize W k) = none := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
  exact rayRef_starSize

theorem isSome_frame_addRay (n : Nat) :
    ((frame (addRay W k x) T) n).isSome ↔ ((frame W T) n).isSome := by
  show ((RawConstellation.disjointUnion _ _) n).isSome ↔
    ((RawConstellation.disjointUnion _ _) n).isSome
  unfold RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte, isSome_addRay]
  · simp only [hn, ↓reduceIte]

theorem linked_frame_addRay {i j : Nat} (h : (frame W T).Linked selectStable i j) :
    (frame (addRay W k x) T).Linked selectStable i j := by
  obtain ⟨r, s, hd⟩ := h
  exact RawConstellation.linked_of_rayRef (a := (i, r.index.val)) (b := (j, s.index.val))
    (rayRef_frame_addRay_of_rayRef r.rayRef_eq) (rayRef_frame_addRay_of_rayRef s.rayRef_eq) hd

/-- **The appended ray is unlinked**: no ray of `addRay W k x ⊎ T` is dual to it. -/
def AddedRayUnlinked (W T : RawConstellation signature) (k : Nat) (x : Term signature) : Prop :=
  ∀ (b : Nat × Nat) (y : Term signature), (frame (addRay W k x) T).rayRef b.1 b.2 = some y →
    ¬ Dual selectStable x y

/-- **The links of the extended frame are links of the frame**, at the same references. -/
theorem AddedRayUnlinked.linkedRefs (hf : AddedRayUnlinked W T k x) {a b : Nat × Nat}
    (h : (frame (addRay W k x) T).LinkedRefs selectStable a b) :
    (frame W T).LinkedRefs selectStable a b := by
  obtain ⟨v, w, ha, hb, hd⟩ := h
  rcases rayRef_frame_addRay ha with ha' | ⟨-, -, -, rfl⟩
  · rcases rayRef_frame_addRay hb with hb' | ⟨-, -, -, rfl⟩
    · exact ⟨v, w, ha', hb', hd⟩
    · exact absurd hd.symm (hf a v ha)
  · exact absurd hd (hf b w hb)

theorem AddedRayUnlinked.atMostOnePartner (hf : AddedRayUnlinked W T k x)
    (h : (frame W T).AtMostOnePartner selectStable) :
    (frame (addRay W k x) T).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc =>
    RawConstellation.atMostOnePartner_iff_linked.mp h a b c (hf.linkedRefs hb) (hf.linkedRefs hc)

theorem AddedRayUnlinked.dependencyAcyclic (hf : AddedRayUnlinked W T k x)
    (h : DependencyAcyclic (frame W T) selectStable) :
    DependencyAcyclic (frame (addRay W k x) T) selectStable :=
  DependencyAcyclic.of_sameRefs (fun _ _ v w ha hb hd => hf.linkedRefs ⟨v, w, ha, hb, hd⟩) h

theorem AddedRayUnlinked.linksSolvedBySubstitutions (hf : AddedRayUnlinked W T k x)
    {κ : Nat → Nat → Term signature}
    (h : (frame W T).LinksSolvedBySubstitutions selectStable κ) :
    (frame (addRay W k x) T).LinksSolvedBySubstitutions selectStable κ := by
  intro i j r s hd
  obtain ⟨v, w, ha, hb, hd'⟩ := hf.linkedRefs (a := (i, r.index.val)) (b := (j, s.index.val))
    ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
  have ev : v = r.value :=
    Option.some.inj ((rayRef_frame_addRay_of_rayRef ha).symm.trans r.rayRef_eq)
  have ew : w = s.value :=
    Option.some.inj ((rayRef_frame_addRay_of_rayRef hb).symm.trans s.rayRef_eq)
  obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s', -, hs'v⟩ := RawConstellation.exists_ray_of_rayRef hb
  have := h r' s' (by rw [hr'v, hs'v]; exact hd')
  rw [hr'v, hs'v, ev, ew] at this
  exact this

end Free

/-! ## Closure: an unlinked extra ray keeps orthogonality

`W` is a twin of a generic side `G`, orthogonal to a test side `Y`, against which it is pairwise
unifiable. Appending to a star of `W` a ray `!σℓ ℓ(q)` that unifies neither with `W`'s ray at `ℓ`
nor with any ray of `Y` of the sign `σℓ` at `ℓ` keeps `W ⊎ Y` one class: the links do not change,
and the bridge of `LocalisedStellar.Interface` solves them. -/

section Closure

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **Orthogonality survives an unlinked extra ray.** -/
theorem orthogonal_addRay {W G Y : RawConstellation signature}
    (hW : VehicleSide W S σ) (hG : GenericSide G S σ) (tw : Twin W G) (hY : TestSide Y S σ)
    (hGY : Orthogonal S G Y) (hty : PairwiseUnifiable W Y σ) (hWY : Orthogonal S W Y)
    {k : Nat} {ℓ : StableSite} (hℓ : S ℓ) {q : Term signature} (hq : PlainTerm q)
    (hint : ∀ k' p m, W.rayRef k' p = some (siteRay (σ ℓ) ℓ m) → ¬ Unifiable q m)
    (hext : ∀ k' p s, Y.rayRef k' p = some (siteRay (σ ℓ) ℓ s) → ¬ Unifiable q s) :
    Orthogonal S (addRay W k (siteRay (!σ ℓ) ℓ q)) Y := by
  have hloc : Located S (frame (addRay W k (siteRay (!σ ℓ) ℓ q)) Y) := fun n p y hy => by
    rcases rayRef_frame_addRay hy with hy | ⟨-, -, -, rfl⟩
    · exact frame_located hW hY n p y hy
    · exact .inl ⟨_, _, _, hℓ, hq, rfl⟩
  have hf : AddedRayUnlinked W Y k (siteRay (!σ ℓ) ℓ q) := by
    intro b y hy hd
    rcases rayRef_frame_addRay hy with hy' | ⟨-, -, -, rfl⟩
    · obtain ⟨c, ℓ', t, s, -, -, -, -, e1, e2, hu⟩ :=
        dual_located (L := S) (L' := S) (.inl ⟨_, _, _, hℓ, hq, rfl⟩)
          (frame_located hW hY _ _ _ hy') hd
      obtain ⟨hc, rfl, rfl⟩ := siteRay_inj e1
      subst e2
      rw [← hc, Bool.not_not] at hy'
      rw [RawConstellation.rayRef_disjointUnion] at hy'
      split at hy'
      · exact hint _ _ _ hy' hu
      · exact hext _ _ _ hy' hu
    · exact not_dual_self _ _ hd
  obtain ⟨hacG, hreachG⟩ := hG.frame_tree hY hGY
  have hac : DependencyAcyclic (frame W Y) selectStable :=
    DependencyAcyclic.of_sameRefs (tw.frame_sameRefs hW hG hY) hacG
  have hreach : ∀ o o' : (frame W Y).Occurrence,
      (frame W Y).LinkReach selectStable o.val o'.val :=
    fun o o' => RawConstellation.LinkReach.mono_linked
      (tw.linked_of_pairwiseUnifiable hW hG hY hty)
      (hreachG ⟨o.val, tw.isSome_frame_fwd o.property⟩ ⟨o'.val, tw.isSome_frame_fwd o'.property⟩)
  obtain ⟨κ, hκ⟩ := (orthogonal_iff_jointlySolvable hW hG tw hY hGY hty).mp hWY
  have hsol : (frame W Y).LinksSolvedBySubstitutions selectStable κ :=
    frame_linksSolvedBySubstitutions hW hY κ (JointlySolvable.solves hκ)
  obtain ⟨N, hN⟩ := hWY.1.1.1
  have hN' : (frame (addRay W k (siteRay (!σ ℓ) ℓ q)) Y).SupportBelow N :=
    fun n hn => hN n ((isSome_frame_addRay n).mp hn)
  have hone : (frame (addRay W k (siteRay (!σ ℓ) ℓ q)) Y).AtMostOnePartner selectStable :=
    hf.atMostOnePartner (frame_atMostOnePartner hW hY)
  obtain ⟨⟨o, ho⟩⟩ := hWY.2.nonempty
  have hreach' : ∀ o' : (frame (addRay W k (siteRay (!σ ℓ) ℓ q)) Y).Occurrence,
      (frame (addRay W k (siteRay (!σ ℓ) ℓ q)) Y).LinkReach selectStable o o'.val :=
    fun o' => RawConstellation.LinkReach.mono_linked (fun i j h => linked_frame_addRay h)
      (hreach ⟨o, ho⟩ ⟨o'.val, (isSome_frame_addRay o'.val).mp o'.property⟩)
  have hsc := singleClass_of_solvedTreeBySubstitutions hN' hone (hf.dependencyAcyclic hac)
    ⟨⟨o, (isSome_frame_addRay o).mpr ho⟩⟩ (fun o₁ o₂ => (hreach' o₁).symm.trans (hreach' o₂))
    (hf.linksSolvedBySubstitutions hsol)
  exact ⟨⟨⟨⟨N, hN'⟩, hone, hsc.finiteClasses⟩, hloc⟩, hsc⟩

end Closure

/-! ## Forcing: no ray of the wrong sign -/

section Forcing

/-- **A plain ground term is its own ground plain part.** -/
theorem groundPlainPart_of_ground {m : Term signature} (hp : PlainTerm m) (hg : Term.Ground m) :
    groundPlainPart m = m := by
  unfold groundPlainPart
  rw [plainPart_of_plain hp, subst_eq_self_of_ground hg]

/-- **Substituting ground terms gives a ground term.** -/
theorem ground_subst {θ : Nat → Term signature} (hθ : ∀ x, Term.Ground (θ x))
    (t : Term signature) : Term.Ground (Term.subst θ t) :=
  (ground_iff_forall_subst_eq _).mpr fun μ => by
    rw [SourceDualDescent.subst_subst]
    exact congrArg (fun f => Term.subst f t) (funext fun x => subst_eq_self_of_ground (hθ x) μ)

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **A generic side adapts to any substitutions of the test side's stars**:
`GenericSide.jointlySolvable` with a family `τ` on the test side in place of the identity. -/
theorem GenericSide.exists_solution_extending {G T : RawConstellation signature}
    (hG : GenericSide G S σ) (hT : TestSide T S σ) (τ : Nat → Nat → Term signature) :
    ∃ κ : Nat → Nat → Term signature, (∀ k', κ (2 * k' + 1) = τ k') ∧
      ∀ (ℓ : StableSite) (k p k' p' v : Nat) (t : Term signature),
        G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v)) →
          T.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t) → κ (2 * k) v = Term.subst (τ k') t := by
  classical
  let part : StableSite → Term signature := fun ℓ =>
    if h : ∃ k p t, T.rayRef k p = some (siteRay (!σ ℓ) ℓ t) then
      Term.subst (τ h.choose) h.choose_spec.choose_spec.choose
    else X
  let κG : Nat → Nat → Term signature := fun k v =>
    if h : ∃ ℓ p, G.rayRef k p = some (siteRay (σ ℓ) ℓ (.var v)) then part h.choose else .var v
  refine ⟨fun n => if n % 2 = 0 then κG (n / 2) else τ (n / 2), fun k' => ?_, ?_⟩
  · simp only [show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * k' + 1) / 2 = k' by omega]
  · intro ℓ k p k' p' v t hv ht
    simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega]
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
    generalize h2.choose = k₀ at h3 ⊢
    have e := hT.uniq h3 ht
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [ht] at h3
    rw [(siteRay_inj (Option.some.inj h3)).2.2]

/-- **The ground plain family on the test side's stars**: `β` at the star `j₁`, the identity
elsewhere, then `groundPlainPart` (plain and ground). -/
def groundPlainFamily (j₁ : Nat) (β : Nat → Term signature) (j' : Nat) (x : Nat) :
    Term signature :=
  groundPlainPart (if j' = j₁ then β x else .var x)

theorem groundPlainFamily_self (j₁ : Nat) (β : Nat → Term signature) :
    groundPlainFamily j₁ β j₁ = fun x => groundPlainPart (β x) :=
  funext fun x => by simp [groundPlainFamily]

theorem groundPlainFamily_of_ne {j₁ j' : Nat} (β : Nat → Term signature) (h : j' ≠ j₁) :
    groundPlainFamily j₁ β j' = fun x => groundPlainPart (.var x) :=
  funext fun x => by simp [groundPlainFamily, h]

/-- **The forcing argument.** `W` is a payload change of the generic side `G`, with the ground
payload `m` at its ray at `ℓ`, and both are orthogonal to the test side `Φ`. Suppose `Φ` has a ray
of the sign `σ ℓ` at `ℓ` (the *wrong* sign for a test side), with payload `q`. Solve `W ⊎ Φ` with
the family `τ` on `Φ`'s stars (ground, plain), and append to `W`'s star `k₀` the ray `!σℓ ℓ(q')`,
`q' = q[τ j]`. If that is still orthogonal to `Φ`, its only partner is `Φ`'s ray `q`, the family
still solves every link, so the union is acyclic; but `W ⊎ Φ` already joins the two stars, and
the new link closes a cycle (`DependencyAcyclic.not_linkReach_of_omitted_link`). -/
theorem not_orthogonal_addRay_wrongSign {G W Φ : RawConstellation signature}
    (hG : GenericSide G S σ) (hΦ : TestSide Φ S σ) (hW : VehicleSide W S σ) {k₀ p₀ : Nat}
    {ℓ : StableSite} {m : Term signature} (hm : Term.Ground m)
    (hO : PayloadChange W G σ k₀ p₀ ℓ m) (hWΦ : Orthogonal S W Φ)
    (τ : Nat → Nat → Term signature) (τg : ∀ j x, Term.Ground (τ j x))
    (τp : ∀ j x, PlainTerm (τ j x))
    (τm : ∀ j₁ p₁ t, Φ.rayRef j₁ p₁ = some (siteRay (!σ ℓ) ℓ t) → Term.subst (τ j₁) t = m)
    {j pq : Nat} {q : Term signature} (hq : Φ.rayRef j pq = some (siteRay (σ ℓ) ℓ q))
    (hplus : Orthogonal S (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ) : False := by
  obtain ⟨κ, hκodd, hκ⟩ := hG.exists_solution_extending hΦ τ
  have hpq : PlainTerm q := (hΦ.loc.rayRef_siteRay hq).1
  have gq' : Term.Ground (Term.subst (τ j) q) := ground_subst (τg j) q
  have pq' : PlainTerm (Term.subst (τ j) q) := PlainTerm.subst_closed hpq _ (τp j)
  -- `κ` solves the links of `W ⊎ Φ`
  have hsolW : (frame W Φ).LinksSolvedBySubstitutions selectStable κ := by
    refine frame_linksSolvedBySubstitutions hW hΦ κ fun ℓ' k p k' p' w t hv ht _ => ?_
    by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [hO.changed] at hv
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj (Option.some.inj hv)
      rw [subst_eq_self_of_ground hm, hκodd, τm _ _ _ ht]
    · rw [hO.other k p e] at hv
      obtain ⟨ℓ'', v, e2⟩ := hG.var hv
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e2
      rw [hκodd]
      exact hκ _ k p k' p' v t hv ht
  -- `W ⊎ Φ` joins `W`'s star `k₀` to `Φ`'s star `j`
  have hk₀ : (W k₀).isSome := RawConstellation.isSome_of_rayRef hO.changed
  have hreach :=
    RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions
      hWΦ.1.1.1.choose_spec (frame_atMostOnePartner hW hΦ) hsolW hWΦ.2
      ⟨2 * k₀, by simpa only [RawConstellation.disjointUnion_even] using hk₀⟩
      ⟨2 * j + 1, by
        simpa only [RawConstellation.disjointUnion_odd] using RawConstellation.isSome_of_rayRef hq⟩
  -- the new ray and its partner
  have hx : (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef (2 * k₀)
      (starSize W k₀) = some (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q)) :=
    rayRef_frame_addRay_starSize hk₀
  have hy : (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef (2 * j + 1)
      pq = some (siteRay (σ ℓ) ℓ q) := rayRef_frame_addRay_of_rayRef (rayRef_odd hq)
  have hxy : Dual selectStable (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q)) (siteRay (σ ℓ) ℓ q) :=
    (dual_siteRay_iff pq' hpq).mpr ⟨rfl, rfl, Term.var, τ j, by rw [subst_eq_self_of_ground gq']⟩
  have hone : (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).AtMostOnePartner
      selectStable := hplus.1.1.2.1
  have huniq : ∀ (b : Nat × Nat) (y : Term signature),
      (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef b.1 b.2 = some y →
        Dual selectStable (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q)) y → b = (2 * j + 1, pq) :=
    fun b y hb hd => RawConstellation.atMostOnePartner_iff_refs.mp hone
      (2 * k₀, starSize W k₀) b (2 * j + 1, pq) _ _ _ hx hb hy hd hxy
  -- `κ` still solves every link
  have hsol : RawConstellation.LinksSolvedBySubstitutions
      (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ) selectStable κ := by
    have key : ∀ (a : Nat × Nat) (y : Term signature),
        (frame (addRay W k₀ (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef a.1 a.2 = some y →
          Dual selectStable (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q)) y →
            Term.subst (κ (2 * k₀)) (Term.underlying (siteRay (!σ ℓ) ℓ (Term.subst (τ j) q))) =
              Term.subst (κ a.1) (Term.underlying y) := by
      intro a y ha hd
      have e := huniq a y ha hd
      subst e
      rw [hy] at ha
      cases ha
      rw [subst_underlying_siteRay _ _ _ pq', subst_underlying_siteRay _ _ _ hpq,
        subst_eq_self_of_ground gq', hκodd]
    intro i i' r s hd
    rcases rayRef_frame_addRay r.rayRef_eq with hr | ⟨hi, -, -, hrv⟩
    · rcases rayRef_frame_addRay s.rayRef_eq with hs | ⟨hi', -, -, hsv⟩
      · obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s', -, hs'v⟩ := RawConstellation.exists_ray_of_rayRef hs
        have := hsolW r' s' (by rw [hr'v, hs'v]; exact hd)
        rwa [hr'v, hs'v] at this
      · rw [hsv] at hd ⊢
        subst hi'
        exact (key (i, r.index.val) r.value r.rayRef_eq hd.symm).symm
    · rw [hrv] at hd ⊢
      subst hi
      exact key (i', s.index.val) s.value s.rayRef_eq hd
  have hac := hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions
    hplus.1.1.1.choose_spec hsol hplus.2
  refine DependencyAcyclic.not_linkReach_of_omitted_link hac (Φ := frame W Φ)
    (ea := (2 * k₀, starSize W k₀)) (eb := (2 * j + 1, pq))
    (fun _ _ v w ha hb hd => ⟨v, w, rayRef_frame_addRay_of_rayRef ha,
      rayRef_frame_addRay_of_rayRef hb, hd⟩) hx hy hxy
    (by show 2 * k₀ ≠ 2 * j + 1; omega)
    (fun a b v w ha hb _ => ⟨fun ⟨ea, _⟩ => ?_, fun ⟨_, eb⟩ => ?_⟩) hreach
  · subst ea
    rw [rayRef_frame_starSize] at ha
    cases ha
  · subst eb
    rw [rayRef_frame_starSize] at hb
    cases hb

/-- **No ray of the wrong sign.** A test side `Φ` orthogonal, for two distinct ground payloads
`m₀ ≠ m₁`, to a generic side and its payload change `W` with that payload at `ℓ`, and to every
`W` with a ground ray `!σℓ ℓ(q')`, `q' ≠ m`, appended to the changed star, has no ray of the sign
`σ ℓ` at `ℓ`. The payload `m` is chosen so that `q' ≠ m`: through the test side's own ray at `ℓ`
when it shares the star (`TestSide.free`), otherwise by avoiding one ground term. -/
theorem no_wrongSign_ray {Φ : RawConstellation signature} (hΦ : TestSide Φ S σ) {ℓ : StableSite}
    {m₀ m₁ : Term signature} (g₀ : Term.Ground m₀) (g₁ : Term.Ground m₁) (p₀ : PlainTerm m₀)
    (p₁ : PlainTerm m₁) (hne : m₀ ≠ m₁)
    (hfam : ∀ m, m = m₀ ∨ m = m₁ → ∃ (G W : RawConstellation signature) (k₀ p₀ : Nat),
      GenericSide G S σ ∧ Orthogonal S G Φ ∧ VehicleSide W S σ ∧ PayloadChange W G σ k₀ p₀ ℓ m ∧
      Orthogonal S W Φ ∧ ∀ q', PlainTerm q' → Term.Ground q' → q' ≠ m →
        Orthogonal S (addRay W k₀ (siteRay (!σ ℓ) ℓ q')) Φ)
    {j pq : Nat} {q : Term signature} (hq : Φ.rayRef j pq = some (siteRay (σ ℓ) ℓ q)) : False := by
  classical
  have pq : PlainTerm q := (hΦ.loc.rayRef_siteRay hq).1
  by_cases hA : ∃ p₁ t, Φ.rayRef j p₁ = some (siteRay (!σ ℓ) ℓ t)
  · -- `Φ`'s own ray at `ℓ` shares the star `j`: any payload will do
    obtain ⟨p₁', t, ht⟩ := hA
    have pt : PlainTerm t := (hΦ.loc.rayRef_siteRay ht).1
    obtain ⟨G, W, k₀, p₀', hG, hGΦ, hW, hO, hWΦ, hplus⟩ := hfam m₀ (.inl rfl)
    obtain ⟨α, β, hαβ⟩ := pairwiseUnifiable_of_payloadChange hG hΦ hGΦ hW hO hWΦ hO.changed ht
    rw [subst_eq_self_of_ground g₀ α] at hαβ
    refine not_orthogonal_addRay_wrongSign hG hΦ hW g₀ hO hWΦ (groundPlainFamily j β)
      (fun _ _ => ground_groundPlainPart _) (fun _ _ => plainTerm_groundPlainPart _)
      (fun j₁ p₂ t' ht' => ?_) hq
      (hplus _ (PlainTerm.subst_closed pq _ fun _ => plainTerm_groundPlainPart _)
        (ground_subst (fun _ => ground_groundPlainPart _) _) fun h => ?_)
    · have e := hΦ.uniq ht' ht
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e1, e2] at ht'
      rw [e1]
      rw [ht] at ht'
      obtain ⟨-, -, e3⟩ := siteRay_inj (Option.some.inj ht')
      rw [← e3, groundPlainFamily_self, subst_groundPlainPart pt β, ← hαβ,
        groundPlainPart_of_ground p₀ g₀]
    · apply hΦ.free ht hq
      refine ⟨fun x => groundPlainPart (β x), fun x => groundPlainPart (β x), ?_⟩
      rw [subst_groundPlainPart pt β, ← hαβ, groundPlainPart_of_ground p₀ g₀, ← h,
        groundPlainFamily_self]
  · -- otherwise choose `m` away from the ground image of `q`
    have hm : (if groundPlainPart q = m₀ then m₁ else m₀) = m₀ ∨
        (if groundPlainPart q = m₀ then m₁ else m₀) = m₁ := by
      by_cases h : groundPlainPart q = m₀ <;> simp [h]
    have hmq : groundPlainPart q ≠ (if groundPlainPart q = m₀ then m₁ else m₀) := by
      by_cases h : groundPlainPart q = m₀
      · simp only [h, ↓reduceIte]; exact hne
      · simp only [h, ↓reduceIte]; exact h
    generalize hmdef : (if groundPlainPart q = m₀ then m₁ else m₀) = m at hm hmq
    have gm : Term.Ground m := by rcases hm with h | h <;> rw [h] <;> assumption
    have pm : PlainTerm m := by rcases hm with h | h <;> rw [h] <;> assumption
    obtain ⟨G, W, k₀, p₀', hG, hGΦ, hW, hO, hWΦ, hplus⟩ := hfam m hm
    obtain ⟨j₁, β, hj₁, hβ⟩ : ∃ (j₁ : Nat) (β : Nat → Term signature), j₁ ≠ j ∧
        ∀ j₂ p t, Φ.rayRef j₂ p = some (siteRay (!σ ℓ) ℓ t) →
          j₂ = j₁ ∧ Term.subst β t = m := by
      by_cases hB : ∃ j₁ p₁ t, Φ.rayRef j₁ p₁ = some (siteRay (!σ ℓ) ℓ t)
      · obtain ⟨j₁, p₁, t, ht⟩ := hB
        obtain ⟨α, β, hαβ⟩ :=
          pairwiseUnifiable_of_payloadChange hG hΦ hGΦ hW hO hWΦ hO.changed ht
        rw [subst_eq_self_of_ground gm α] at hαβ
        refine ⟨j₁, β, fun e => hA ⟨p₁, t, e ▸ ht⟩, fun j₂ p₂ t' ht' => ?_⟩
        have e := hΦ.uniq ht' ht
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [ht] at ht'
        obtain ⟨-, -, e3⟩ := siteRay_inj (Option.some.inj ht')
        exact ⟨rfl, e3 ▸ hαβ.symm⟩
      · exact ⟨j + 1, Term.var, by omega, fun j₂ p t ht => (hB ⟨j₂, p, t, ht⟩).elim⟩
    have hq' : Term.subst (groundPlainFamily j₁ β j) q = groundPlainPart q := by
      rw [groundPlainFamily_of_ne β (Ne.symm hj₁), subst_groundPlainPart pq, Term.subst_var]
    refine not_orthogonal_addRay_wrongSign hG hΦ hW gm hO hWΦ (groundPlainFamily j₁ β)
      (fun _ _ => ground_groundPlainPart _) (fun _ _ => plainTerm_groundPlainPart _)
      (fun j₂ p t ht => ?_) hq
      (hplus _ (by rw [hq']; exact plainTerm_groundPlainPart _)
        (by rw [hq']; exact ground_groundPlainPart _) (by rw [hq']; exact hmq))
    obtain ⟨e1, hβt⟩ := hβ j₂ p t ht
    have pt : PlainTerm t := (hΦ.loc.rayRef_siteRay ht).1
    rw [e1, groundPlainFamily_self, subst_groundPlainPart pt β, hβt,
      groundPlainPart_of_ground pm gm]

end Forcing

/-! ## Membership of the extended payload change -/

section Membership

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The extended constellation is in `𝒰ᵒ`**: it has no link. -/
theorem universe_addRay {W : RawConstellation signature} (hW : VehicleSide W S σ)
    (hU : Universe S W) {k : Nat} {ℓ : StableSite} (hℓ : S ℓ) {q : Term signature}
    (hq : PlainTerm q)
    (hint : ∀ k' p m, W.rayRef k' p = some (siteRay (σ ℓ) ℓ m) → ¬ Unifiable q m) :
    Universe S (addRay W k (siteRay (!σ ℓ) ℓ q)) := by
  obtain ⟨N, hN⟩ := hU.1.1
  have hN' : (addRay W k (siteRay (!σ ℓ) ℓ q)).SupportBelow N := fun n hn => by
    rw [isSome_addRay] at hn; exact hN n hn
  have side : ∀ {a b : Nat × Nat} {y z : Term signature}, W.rayRef a.1 a.2 = some y →
      (addRay W k (siteRay (!σ ℓ) ℓ q)).rayRef b.1 b.2 = some z →
        ¬ Dual selectStable y z := by
    intro a b y z ha hb hd
    obtain ⟨ℓ₁, w₁, -, hw₁, rfl⟩ := hW.isSiteRay ha
    rcases rayRef_addRay hb with hb | ⟨-, -, -, rfl⟩
    · obtain ⟨ℓ₂, w₂, -, hw₂, rfl⟩ := hW.isSiteRay hb
      obtain ⟨hb', rfl, -⟩ := (dual_siteRay_iff hw₁ hw₂).mp hd
      exact (Bool.eq_not_self _).mp hb'
    · obtain ⟨-, rfl, hu⟩ := (dual_siteRay_iff hw₁ hq).mp hd
      exact hint _ _ _ ha hu.symm
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b y z ha hb hd => ?_) hN',
    fun n p y hy => ?_⟩
  · rcases rayRef_addRay ha with ha | ⟨-, -, -, rfl⟩
    · exact side ha hb hd
    · rcases rayRef_addRay hb with hb | ⟨-, -, -, rfl⟩
      · exact side hb ha hd.symm
      · exact not_dual_self _ _ hd
  · rcases rayRef_addRay hy with hy | ⟨-, -, -, rfl⟩
    · obtain ⟨ℓ', w, hℓ', hw, rfl⟩ := hW.isSiteRay hy
      exact .inl ⟨_, _, _, hℓ', hw, rfl⟩
    · exact .inl ⟨_, _, _, hℓ, hq, rfl⟩

/-- **Closure of an orthogonal under the extension**: if every `Y ∈ Z` is a test side with no ray
of the sign `σ ℓ` at `ℓ`, pairwise unifiable against `W`, and the payload change `W` and its
generic twin are in `Z^⊥`, so is `W` with a ray `!σℓ ℓ(q)` appended, when `q` does not unify with
`W`'s ray at `ℓ`. -/
theorem addRay_mem_neg {Z : PreBehaviour signature} {W G : RawConstellation signature}
    (hW : VehicleSide W S σ) (hG : GenericSide G S σ) (tw : Twin W G) (hGZ : neg S Z G)
    (hWZ : neg S Z W) {ℓ : StableSite}
    (hZ : ∀ Y, Z Y → TestSide Y S σ ∧ ∀ k p s, Y.rayRef k p ≠ some (siteRay (σ ℓ) ℓ s))
    (hty : ∀ Y, Z Y → PairwiseUnifiable W Y σ) {k : Nat} (hℓ : S ℓ) {q : Term signature}
    (hq : PlainTerm q)
    (hint : ∀ k' p m, W.rayRef k' p = some (siteRay (σ ℓ) ℓ m) → ¬ Unifiable q m) :
    neg S Z (addRay W k (siteRay (!σ ℓ) ℓ q)) :=
  ⟨universe_addRay hW hWZ.1 hℓ hq hint, fun Y hY =>
    (orthogonal_addRay hW hG tw (hZ Y hY).1 (hGZ.2 Y hY).symm (hty Y hY) (hWZ.2 Y hY).symm hℓ hq
      hint fun k' p s h _ => (hZ Y hY).2 k' p s h).symm⟩

/-- **A ground payload does not unify with a different ground payload.** -/
theorem not_unifiable_of_ground {q m : Term signature} (hq : Term.Ground q)
    (hm : Term.Ground m) (h : q ≠ m) : ¬ Unifiable q m := fun ⟨α, β, e⟩ =>
  h (by rw [subst_eq_self_of_ground hq α, subst_eq_self_of_ground hm β] at e; exact e)

end Membership

/-! ## Ground payloads at every negative leaf -/

section Rich

/-- **`ℓ` is a leaf of `C` at `w` with the negative literal `Xᵢ^⊥`.** -/
def NegAtomAt : Formula → SequentVertex → StableSite → Nat → Prop
  | .atom _, _, _, _ => False
  | .negAtom i, w, ℓ, j => ℓ = .address w ∧ j = i
  | .tensor a b, w, ℓ, j => NegAtomAt a (child w .left) ℓ j ∨ NegAtomAt b (child w .right) ℓ j
  | .par a b, w, ℓ, j => NegAtomAt a (child w .left) ℓ j ∨ NegAtomAt b (child w .right) ℓ j

theorem exists_negAtomAt_of_isNegativeLeaf : ∀ (C : Formula) (w : SequentVertex)
    (ℓ : StableSite), isNegativeLeaf C w ℓ = true → ∃ i, NegAtomAt C w ℓ i
  | .atom _, _, _, h => by simp [isNegativeLeaf] at h
  | .negAtom i, w, ℓ, h => ⟨i, by simpa [isNegativeLeaf] using h, rfl⟩
  | .tensor a b, w, ℓ, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf a _ ℓ h; exact ⟨i, .inl hi⟩
      · obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf b _ ℓ h; exact ⟨i, .inr hi⟩
  | .par a b, w, ℓ, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf a _ ℓ h; exact ⟨i, .inl hi⟩
      · obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf b _ ℓ h; exact ⟨i, .inr hi⟩

/-- **A sign map with the leaf signs is `false` at a leaf `Xᵢ^⊥`.** -/
theorem eq_false_of_negAtomAt {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex),
    HasLeafSigns σ C w → ∀ ℓ i, NegAtomAt C w ℓ i → σ ℓ = false
  | .atom _, _, _, _, _, h => h.elim
  | .negAtom _, _, h, _, _, ⟨rfl, _⟩ => h
  | .tensor a b, _, ⟨ha, hb⟩, ℓ, i, h =>
      h.elim (eq_false_of_negAtomAt a _ ha ℓ i) (eq_false_of_negAtomAt b _ hb ℓ i)
  | .par a b, _, ⟨ha, hb⟩, ℓ, i, h =>
      h.elim (eq_false_of_negAtomAt a _ ha ℓ i) (eq_false_of_negAtomAt b _ hb ℓ i)

/-- **Every negative leaf carries every ground payload `i·c` in some witness** of the explicit
family `FormulaWitness` (unions at `⊗`, joins at `⅋`; a ground payload is not renamed by a
join). -/
theorem exists_formulaWitness_negAtomAt {σ : StableSite → Bool} : ∀ (C : Formula)
    (w : SequentVertex), HasLeafSigns σ C w →
    ∀ ℓ i, NegAtomAt C w ℓ i → ∀ c, Term.Ground c → PlainTerm c →
      ∃ W G k p, FormulaWitness C w W G ∧
        W.rayRef k p = some (siteRay false ℓ (dot (indexTerm i) c))
  | .atom _, _, _, _, _, h, _, _, _ => h.elim
  | .negAtom i, w, _, ℓ, j, ⟨hℓ, hj⟩, c, gc, pc => by
      rw [hℓ, hj]
      refine ⟨oneRay false (.address w) (dot (indexTerm i) c), oneRay false (.address w) X, 0, 0,
        ⟨rfl, dot (indexTerm i) c, plainTerm_dot_indexTerm i pc,
          oneRay_test (plainTerm_dot_indexTerm i pc) ?_, rfl⟩,
        rayRef_oneRay_zero false _ _⟩
      exact ⟨Term.var, fun _ => c, by
        rw [subst_eq_self_of_ground (ground_dot_indexTerm i gc), subst_indexX]⟩
  | .tensor a b, w, ⟨ha, hb⟩, ℓ, i, h, c, gc, pc => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, hw, hr⟩ := exists_formulaWitness_negAtomAt a _ ha ℓ i h c gc pc
        obtain ⟨G₂, h₂⟩ := (interface_interp_of_hasLeafSigns b _ hb).base
        exact ⟨_, _, 2 * k, p, ⟨W₁, G₁, G₂, G₂, hw, h₂, rfl, rfl⟩, ProofStructure.rayRef_even hr⟩
      · obtain ⟨W₂, G₂, k, p, hw, hr⟩ := exists_formulaWitness_negAtomAt b _ hb ℓ i h c gc pc
        obtain ⟨G₁, h₁⟩ := (interface_interp_of_hasLeafSigns a _ ha).base
        exact ⟨_, _, 2 * k + 1, p, ⟨G₁, G₁, W₂, G₂, h₁, hw, rfl, rfl⟩, rayRef_odd hr⟩
  | .par a b, w, ⟨ha, hb⟩, ℓ, i, h, c, gc, pc => by
      have gm : Term.Ground (dot (indexTerm i) c : Term signature) := ground_dot_indexTerm i gc
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, hw, hr⟩ := exists_formulaWitness_negAtomAt a _ ha ℓ i h c gc pc
        obtain ⟨G₂, h₂⟩ := (interface_interp_of_hasLeafSigns b _ hb).base
        obtain ⟨b', hb'⟩ := ((interface_interp_of_hasLeafSigns b _ hb).generic h₂).2.exists_isSome
          (SitePartition.formulaSites_nonempty b _)
        have hk : (G₁ k).isSome := ((((interface_interp_of_hasLeafSigns a _ ha).member hw).2.2).occ
          k).mp (RawConstellation.isSome_of_rayRef hr)
        refine ⟨_, _, 2 * k, p, ⟨W₁, G₁, G₂, G₂, k, b', hw, h₂, hk, hb', rfl, rfl⟩, ?_⟩
        rw [rayRef_joinedUnion_joined_left hb' hr, rename_siteRay, rename_eq_self_of_ground gm]
      · obtain ⟨W₂, G₂, k, p, hw, hr⟩ := exists_formulaWitness_negAtomAt b _ hb ℓ i h c gc pc
        obtain ⟨G₁, h₁⟩ := (interface_interp_of_hasLeafSigns a _ ha).base
        obtain ⟨a', ha'⟩ := ((interface_interp_of_hasLeafSigns a _ ha).generic h₁).2.exists_isSome
          (SitePartition.formulaSites_nonempty a _)
        have hk : (G₂ k).isSome := ((((interface_interp_of_hasLeafSigns b _ hb).member hw).2.2).occ
          k).mp (RawConstellation.isSome_of_rayRef hr)
        refine ⟨_, _, 2 * a', starSize G₁ a' + p,
          ⟨G₁, G₁, W₂, G₂, a', k, h₁, hw, ha', hk, rfl, rfl⟩, ?_⟩
        rw [rayRef_joinedUnion_joined_right ha' hr, rename_siteRay, rename_eq_self_of_ground gm]

/-- **The payload changes of members with a ground payload at a negative leaf**, with their
generic twin. -/
theorem exists_payloadChange_negAtomAt {σ : StableSite → Bool} (C : Formula) (w : SequentVertex)
    (hp : HasLeafSigns σ C w) {ℓ : StableSite} {i : Nat} (h : NegAtomAt C w ℓ i)
    {c : Term signature} (gc : Term.Ground c) (pc : PlainTerm c) :
    ∃ G W k p, interp C w G ∧ GenericSide G (formulaSites C w) σ ∧ interp C w W ∧
      VehicleSide W (formulaSites C w) σ ∧ PayloadChange W G σ k p ℓ (dot (indexTerm i) c) := by
  obtain ⟨W', G, k, p, hw, hr⟩ := exists_formulaWitness_negAtomAt C w hp ℓ i h c gc pc
  have I := interface_interp_of_hasLeafSigns C w hp
  rw [← eq_false_of_negAtomAt C w hp ℓ i h] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.payloadChange hw hr
  exact ⟨G, W, k, p, (I.generic hw).1, (I.generic hw).2, mW, vW, oW⟩

end Rich

/-! ## No negative ray on the positive side

At a leaf `ℓ` of `C` with a positive literal, the members of `⟦C⟧` carry no ray `−ℓ(·)`; at a
leaf with a negative literal, the tests carry none. (The other side may: tests of `Xᵢ` carry rays
`+ℓ(·)` of the member sign.) By induction on `C`: the atoms and the `⊗` step by forcing
(`no_wrongSign_ray`), the `⅋` step by duality (`interp_dual`). -/

section NoNegative

/-- **No ray `−ℓ(·)` in any element of `X`.** -/
def NoNegativeRayAt (X : PreBehaviour signature) (ℓ : StableSite) : Prop :=
  ∀ Φ, X Φ → ∀ k p q, Φ.rayRef k p ≠ some (siteRay false ℓ q)

/-- **The sign normal form of a formula**: at a positive leaf its members, at a negative leaf its
tests, carry no negative ray. -/
def SignNormalForm (C : Formula) : Prop :=
  ∀ w, (∀ ℓ, formulaSites C w ℓ → isNegativeLeaf C w ℓ = false →
      NoNegativeRayAt (interp C w) ℓ) ∧
    (∀ ℓ, formulaSites C w ℓ → isNegativeLeaf C w ℓ = true → NoNegativeRayAt (tests C w) ℓ)

theorem formulaSites_of_negAtomAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {i : Nat},
    NegAtomAt C w ℓ i → formulaSites C w ℓ
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, ⟨h, _⟩ => h
  | .tensor _ _, _, _, _, h =>
      h.elim (fun h => .inl (formulaSites_of_negAtomAt h))
        (fun h => .inr (formulaSites_of_negAtomAt h))
  | .par _ _, _, _, _, h =>
      h.elim (fun h => .inl (formulaSites_of_negAtomAt h))
        (fun h => .inr (formulaSites_of_negAtomAt h))

theorem isNegativeLeaf_of_negAtomAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {i : Nat}, NegAtomAt C w ℓ i → isNegativeLeaf C w ℓ = true
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, ⟨h, _⟩ => by simp [isNegativeLeaf, h]
  | .tensor _ _, _, _, _, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true]
      exact h.elim (fun h => .inl (isNegativeLeaf_of_negAtomAt h))
        (fun h => .inr (isNegativeLeaf_of_negAtomAt h))
  | .par _ _, _, _, _, h => by
      simp only [isNegativeLeaf, Bool.or_eq_true]
      exact h.elim (fun h => .inl (isNegativeLeaf_of_negAtomAt h))
        (fun h => .inr (isNegativeLeaf_of_negAtomAt h))

/-- **The sign normal form passes to the dual**: the tests of `C^⊥` are the members of `C`. -/
theorem SignNormalForm.dual {C : Formula} (h : SignNormalForm C) : SignNormalForm C.dual :=
  fun w => by
    refine ⟨fun ℓ hℓ hn => ?_, fun ℓ hℓ hn => ?_⟩
    · rw [formulaSites_dual] at hℓ
      rw [isNegativeLeaf_dual C w ℓ hℓ] at hn
      rw [interp_dual]
      exact (h w).2 ℓ hℓ (by cases e : isNegativeLeaf C w ℓ <;> simp_all)
    · rw [formulaSites_dual] at hℓ
      rw [isNegativeLeaf_dual C w ℓ hℓ] at hn
      rw [tests_dual]
      exact (h w).1 ℓ hℓ (by cases e : isNegativeLeaf C w ℓ <;> simp_all)

/-- **Two distinct ground payloads at the index `i`.** -/
theorem dot_indexTerm_zero_ne_one (i : Nat) :
    (dot (indexTerm i) (indexTerm 0) : Term signature) ≠ dot (indexTerm i) (indexTerm 1) :=
  fun h => absurd (indexTerm_injective (dot_inj h).2) (by decide)

theorem exists_ground_eq_dot_indexTerm {i : Nat} {m : Term signature}
    (hm : m = dot (indexTerm i) (indexTerm 0) ∨ m = dot (indexTerm i) (indexTerm 1)) :
    ∃ c, Term.Ground c ∧ PlainTerm c ∧ m = dot (indexTerm i) c := by
  rcases hm with rfl | rfl
  · exact ⟨_, ground_indexTerm 0, plainTerm_indexTerm 0, rfl⟩
  · exact ⟨_, ground_indexTerm 1, plainTerm_indexTerm 1, rfl⟩

/-- **The forcing step through the dual side.** `ℓ` is a negative leaf of `D` with literal
`Xᵢ^⊥`, and `⟦D⟧_w = Z^⊥` where every element of `Z` is in `𝒰ᵒ` and carries no negative ray at
`ℓ`. Then no test of `D` carries one. The generic member of `D` and its payload changes with the
ground payloads `i·r`, `i·(l·r)` (`exists_payloadChange_negAtomAt`) are the vehicle side;
extending them stays in `Z^⊥` (`addRay_mem_neg`); `no_wrongSign_ray` concludes. -/
theorem noNegativeRayAt_tests_of_eq_neg (D : Formula) (w : SequentVertex) {ℓ : StableSite}
    {i : Nat} (hi : NegAtomAt D w ℓ i) {Z : PreBehaviour signature}
    (hXZ : interp D w = neg (formulaSites D w) Z)
    (hZ : ∀ Y, Z Y → Universe (formulaSites D w) Y ∧
      ∀ k p s, Y.rayRef k p ≠ some (siteRay false ℓ s)) :
    NoNegativeRayAt (tests D w) ℓ := by
  intro Φ hΦ j pq q hq
  have hpol : HasLeafSigns (leafSign D w) D w := hasLeafSigns_of_agree _ D w fun _ _ => rfl
  have hσ : leafSign D w ℓ = false := eq_false_of_negAtomAt D w hpol ℓ i hi
  have I := interface_interp D w
  have hpre := (I.test_facts hΦ).1
  have hS : formulaSites D w ℓ := formulaSites_of_negAtomAt hi
  refine no_wrongSign_ray hpre (ground_dot_indexTerm i (ground_indexTerm 0))
    (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_)
    (show Φ.rayRef j pq = some (siteRay (leafSign D w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨G, W, k, p, mG, gG, mW, vW, oW⟩ := exists_payloadChange_negAtomAt D w hpol hi gc pc
  refine ⟨G, W, k, p, gG, hΦ.2 G mG, vW, oW, hΦ.2 W mW, fun q' pq' gq' hne' => hΦ.2 _ ?_⟩
  have mGZ : neg (formulaSites D w) Z G := hXZ ▸ mG
  have mWZ : neg (formulaSites D w) Z W := hXZ ▸ mW
  have hpreZ : ∀ Y, Z Y → TestSide Y (formulaSites D w) (leafSign D w) := fun Y hY =>
    (I.test_facts (show neg (formulaSites D w) (interp D w) Y by
      rw [hXZ]; exact mem_neg_neg (hZ Y hY).1 hY)).1
  rw [hXZ]
  refine addRay_mem_neg vW gG oW.twin mGZ mWZ (fun Y hY => ⟨hpreZ Y hY, ?_⟩)
    (fun Y hY => pairwiseUnifiable_of_payloadChange gG (hpreZ Y hY) (mGZ.2 Y hY).symm vW oW
      (mWZ.2 Y hY).symm) hS pq' (fun k' p' m' h => ?_)
  · rw [hσ]; exact (hZ Y hY).2
  · have e := vW.uniq h oW.changed
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [oW.changed] at h
    obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj h)
    exact not_unifiable_of_ground gq' (ground_dot_indexTerm i gc) hne'

/-- **The atoms**: no member of `Ωᵒ_i` carries a negative ray. `noNegativeRayAt_tests_of_eq_neg`
at `Xᵢ^⊥`, whose interpretation is the orthogonal of the generators `[+ℓ(X)]`, `[+ℓ(i·Y)]`. -/
theorem signNormalForm_atom (i : Nat) : SignNormalForm (.atom i) := fun w => by
  refine ⟨fun ℓ hℓ _ => ?_, fun ℓ _ hn => by simp [isNegativeLeaf] at hn⟩
  have hℓ' : ℓ = .address w := hℓ
  subst hℓ'
  have hZ : ∀ Y, generators i (.address w) Y → Universe (formulaSites (.negAtom i) w) Y ∧
      ∀ k p s, Y.rayRef k p ≠ some (siteRay false (.address w) s) := fun Y hY =>
    ⟨generators_universe Y hY, fun k p s h => by
      rcases hY with rfl | rfl <;>
        exact absurd (siteRay_inj (rayRef_ofList_unaryStar h).2.2).1 (by decide)⟩
  have h := noNegativeRayAt_tests_of_eq_neg (.negAtom i) w ⟨rfl, rfl⟩
    (Z := generators i (.address w))
    (show neg (addressSite w) (neg (addressSite w) (neg (addressSite w) (generators i _))) = _ from
      neg_neg_neg _ _ generators_universe) hZ
  rw [show tests (.negAtom i) w = interp (.atom i) w from tests_dual (.atom i) w] at h
  exact h

/-- **The tests of `a ⊗ b` at a negative leaf of `a`**, by forcing: the generic member of `a`
and its payload changes, beside a generic member of `b`. -/
theorem noNegativeRayAt_tests_tensor_left (a b : Formula) (w : SequentVertex) {ℓ : StableSite}
    {i : Nat} (hi : NegAtomAt a (child w .left) ℓ i)
    (ha : NoNegativeRayAt (tests a (child w .left)) ℓ) :
    NoNegativeRayAt (tests (.tensor a b) w) ℓ := by
  intro Φ hΦ j pq q hq
  obtain ⟨pa, pb⟩ : HasLeafSigns (leafSign (.tensor a b) w) (.tensor a b) w :=
    hasLeafSigns_of_agree _ _ w fun _ _ => rfl
  have hσ : leafSign (.tensor a b) w ℓ = false :=
    eq_false_of_negAtomAt (.tensor a b) w ⟨pa, pb⟩ ℓ i (.inl hi)
  have hpre := ((interface_interp (.tensor a b) w).test_facts hΦ).1
  have IA := interface_interp_of_hasLeafSigns a _ pa
  have IB := interface_interp_of_hasLeafSigns b _ pb
  have hdis := formulaSites_apart a b w
  have hΦZ : neg (formulaSites (.tensor a b) w)
      ((interp a (child w .left)).pretensor (interp b (child w .right))) Φ := by
    have e : tests (.tensor a b) w = neg (formulaSites (.tensor a b) w)
        ((interp a (child w .left)).pretensor (interp b (child w .right))) := by
      show neg _ (neg _ (neg _ _)) = _
      exact neg_neg_neg _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ Universe.union hdis (interp_sub a _ Y₁ h₁) (interp_sub b _ Y₂ h₂)
    rw [← e]; exact hΦ
  refine no_wrongSign_ray hpre (ground_dot_indexTerm i (ground_indexTerm 0))
    (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_)
    (show Φ.rayRef j pq = some (siteRay (leafSign (.tensor a b) w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨GA, WA, k, p, mGA, gGA, mWA, vWA, oWA⟩ := exists_payloadChange_negAtomAt a _ pa hi gc pc
  obtain ⟨GB, hGB⟩ := IB.base
  obtain ⟨mGB, gGB⟩ := IB.generic hGB
  refine ⟨GA.disjointUnion GB, WA.disjointUnion GB, 2 * k, p, gGA.union gGB hdis,
    hΦZ.2 _ ⟨GA, GB, mGA, mGB, rfl⟩, vWA.union gGB.vehicleSide hdis, oWA.union_left,
    hΦZ.2 _ ⟨WA, GB, mWA, mGB, rfl⟩, fun q' pq' gq' hne' => ?_⟩
  rw [addRay_disjointUnion_even]
  refine hΦZ.2 _ ⟨_, GB, ?_, mGB, rfl⟩
  have hXZ : interp a (child w .left) =
      neg (formulaSites a (child w .left)) (tests a (child w .left)) :=
    (neg_neg_interp a _).symm
  rw [hXZ] at mGA mWA ⊢
  refine addRay_mem_neg vWA gGA oWA.twin mGA mWA
    (fun Y hY => ⟨(IA.test_facts hY).1, by rw [hσ]; exact ha Y hY⟩)
    (fun Y hY => pairwiseUnifiable_of_payloadChange gGA (IA.test_facts hY).1 (mGA.2 Y hY).symm vWA
      oWA (mWA.2 Y hY).symm)
    (formulaSites_of_negAtomAt hi) pq' (fun k' p' m' h => ?_)
  have e := vWA.uniq h oWA.changed
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [oWA.changed] at h
  obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj h)
  exact not_unifiable_of_ground gq' (ground_dot_indexTerm i gc) hne'

/-- **The tests of `a ⊗ b` at a negative leaf of `b`**, symmetrically. -/
theorem noNegativeRayAt_tests_tensor_right (a b : Formula) (w : SequentVertex) {ℓ : StableSite}
    {i : Nat} (hi : NegAtomAt b (child w .right) ℓ i)
    (hb : NoNegativeRayAt (tests b (child w .right)) ℓ) :
    NoNegativeRayAt (tests (.tensor a b) w) ℓ := by
  intro Φ hΦ j pq q hq
  obtain ⟨pa, pb⟩ : HasLeafSigns (leafSign (.tensor a b) w) (.tensor a b) w :=
    hasLeafSigns_of_agree _ _ w fun _ _ => rfl
  have hσ : leafSign (.tensor a b) w ℓ = false :=
    eq_false_of_negAtomAt (.tensor a b) w ⟨pa, pb⟩ ℓ i (.inr hi)
  have hpre := ((interface_interp (.tensor a b) w).test_facts hΦ).1
  have IA := interface_interp_of_hasLeafSigns a _ pa
  have IB := interface_interp_of_hasLeafSigns b _ pb
  have hdis := formulaSites_apart a b w
  have hΦZ : neg (formulaSites (.tensor a b) w)
      ((interp a (child w .left)).pretensor (interp b (child w .right))) Φ := by
    have e : tests (.tensor a b) w = neg (formulaSites (.tensor a b) w)
        ((interp a (child w .left)).pretensor (interp b (child w .right))) := by
      show neg _ (neg _ (neg _ _)) = _
      exact neg_neg_neg _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ Universe.union hdis (interp_sub a _ Y₁ h₁) (interp_sub b _ Y₂ h₂)
    rw [← e]; exact hΦ
  refine no_wrongSign_ray hpre (ground_dot_indexTerm i (ground_indexTerm 0))
    (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_)
    (show Φ.rayRef j pq = some (siteRay (leafSign (.tensor a b) w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨GB, WB, k, p, mGB, gGB, mWB, vWB, oWB⟩ := exists_payloadChange_negAtomAt b _ pb hi gc pc
  obtain ⟨GA, hGA⟩ := IA.base
  obtain ⟨mGA, gGA⟩ := IA.generic hGA
  refine ⟨GA.disjointUnion GB, GA.disjointUnion WB, 2 * k + 1, p, gGA.union gGB hdis,
    hΦZ.2 _ ⟨GA, GB, mGA, mGB, rfl⟩, gGA.vehicleSide.union vWB hdis, oWB.union_right,
    hΦZ.2 _ ⟨GA, WB, mGA, mWB, rfl⟩, fun q' pq' gq' hne' => ?_⟩
  rw [addRay_disjointUnion_odd]
  refine hΦZ.2 _ ⟨GA, _, mGA, ?_, rfl⟩
  have hXZ : interp b (child w .right) =
      neg (formulaSites b (child w .right)) (tests b (child w .right)) :=
    (neg_neg_interp b _).symm
  rw [hXZ] at mGB mWB ⊢
  refine addRay_mem_neg vWB gGB oWB.twin mGB mWB
    (fun Y hY => ⟨(IB.test_facts hY).1, by rw [hσ]; exact hb Y hY⟩)
    (fun Y hY => pairwiseUnifiable_of_payloadChange gGB (IB.test_facts hY).1 (mGB.2 Y hY).symm vWB
      oWB (mWB.2 Y hY).symm)
    (formulaSites_of_negAtomAt hi) pq' (fun k' p' m' h => ?_)
  have e := vWB.uniq h oWB.changed
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [oWB.changed] at h
  obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj h)
  exact not_unifiable_of_ground gq' (ground_dot_indexTerm i gc) hne'

/-- **The `⊗` step.** Members at a positive leaf through the dual
(`noNegativeRayAt_tests_of_eq_neg` on `(a ⊗ b)^⊥`, whose interpretation is the orthogonal of
`⟦a⟧ ⊙ ⟦b⟧`); tests at a negative leaf directly. -/
theorem SignNormalForm.tensor {a b : Formula} (ha : SignNormalForm a) (hb : SignNormalForm b) :
    SignNormalForm (.tensor a b) := fun w => by
  have hdis := formulaSites_apart a b w
  refine ⟨fun ℓ hℓ hpos => ?_, fun ℓ hℓ hneg => ?_⟩
  · have hd : isNegativeLeaf (Formula.tensor a b).dual w ℓ = true := by
      rw [isNegativeLeaf_dual _ w ℓ hℓ, hpos]; rfl
    obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf _ w ℓ hd
    have hpos' : isNegativeLeaf a (child w .left) ℓ = false ∧
        isNegativeLeaf b (child w .right) ℓ = false := by
      simpa [isNegativeLeaf] using hpos
    rw [← tests_dual]
    refine noNegativeRayAt_tests_of_eq_neg _ w hi
      (Z := (interp a (child w .left)).pretensor (interp b (child w .right))) ?_ ?_
    · rw [interp_dual, formulaSites_dual]
      show neg _ (neg _ (neg _ _)) = _
      exact neg_neg_neg _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ Universe.union hdis (interp_sub a _ Y₁ h₁) (interp_sub b _ Y₂ h₂)
    · rintro Y ⟨Y₁, Y₂, h₁, h₂, rfl⟩
      refine ⟨by rw [formulaSites_dual]
                 exact Universe.union hdis (interp_sub a _ Y₁ h₁) (interp_sub b _ Y₂ h₂),
        fun k p s h => ?_⟩
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · rcases hℓ with hℓ | hℓ
        · exact (ha _).1 ℓ hℓ hpos'.1 Y₁ h₁ _ _ _ h
        · exact hdis ℓ ((interp_sub a _ Y₁ h₁).2.rayRef_siteRay h).2 hℓ
      · rcases hℓ with hℓ | hℓ
        · exact hdis ℓ hℓ ((interp_sub b _ Y₂ h₂).2.rayRef_siteRay h).2
        · exact (hb _).1 ℓ hℓ hpos'.2 Y₂ h₂ _ _ _ h
  · obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf _ w ℓ hneg
    rcases hi with hi | hi
    · exact noNegativeRayAt_tests_tensor_left a b w hi
        ((ha _).2 ℓ (formulaSites_of_negAtomAt hi) (isNegativeLeaf_of_negAtomAt hi))
    · exact noNegativeRayAt_tests_tensor_right a b w hi
        ((hb _).2 ℓ (formulaSites_of_negAtomAt hi) (isNegativeLeaf_of_negAtomAt hi))

/-- **For every formula and its dual**, by induction on the formula: the `⅋` step is the `⊗`
step of the dual (`SignNormalForm.dual`). -/
theorem signNormalForm_and_dual : ∀ C : Formula, SignNormalForm C ∧ SignNormalForm C.dual
  | .atom i => ⟨signNormalForm_atom i, SignNormalForm.dual (signNormalForm_atom i)⟩
  | .negAtom i => ⟨SignNormalForm.dual (signNormalForm_atom i), signNormalForm_atom i⟩
  | .tensor a b =>
      have h := SignNormalForm.tensor (signNormalForm_and_dual a).1 (signNormalForm_and_dual b).1
      ⟨h, SignNormalForm.dual h⟩
  | .par a b => by
      have h := SignNormalForm.tensor (signNormalForm_and_dual a).2 (signNormalForm_and_dual b).2
      refine ⟨?_, h⟩
      have h' := SignNormalForm.dual h
      rwa [show (Formula.tensor a.dual b.dual).dual = .par a b by
        simp only [Formula.dual, Formula.dual_dual]] at h'

/-- **No wrong-sign pair.** For every formula `C`, address `w`, leaf `ℓ`, test `T` and member `M`
of `C` at `w`, a ray of `T` of the member sign at `ℓ` and a ray of `M` of the test sign at `ℓ`
never coexist; in particular no such pair unifies. At a positive leaf `M` has no negative ray, at
a negative leaf `T` has none (`signNormalForm_and_dual`). -/
theorem no_wrongSign_pair (C : Formula) (w : SequentVertex) {T M : RawConstellation signature}
    (hT : tests C w T) (hM : interp C w M) {ℓ : StableSite} (hℓ : formulaSites C w ℓ)
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (leafSign C w ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!leafSign C w ℓ) ℓ s)) : False := by
  cases e : isNegativeLeaf C w ℓ
  · have := ((signNormalForm_and_dual C).1 w).1 ℓ hℓ e M hM k' p' s
    simp only [leafSign, e, Bool.not_false, Bool.not_true] at hs
    exact this hs
  · have := ((signNormalForm_and_dual C).1 w).2 ℓ hℓ e T hT k p t
    simp only [leafSign, e, Bool.not_true] at ht
    exact this ht

end NoNegative

/-! ## Right-sign pairs unify

The companion of the sign normal form: a test's ray at a leaf and a member's ray there, with their
own signs, always unify (`unifiable_rightSign_pair`). By forcing twice at a positive leaf `Xᵢ`: the
test's payload unifies with `i·Y` (the payload-change member `[+ℓ(i·Y)]`), so `[−ℓ(t)]` is a test of
the atom and the payload change of the test with payload `t` forces the member's payload. The
negative leaves follow by duality. -/

section RightLinks

theorem exists_literalAt : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ → ∃ L v, LiteralAt C w ℓ L v
  | .atom _, w, _, h => ⟨_, w, rfl, rfl, h⟩
  | .negAtom _, w, _, h => ⟨_, w, rfl, rfl, h⟩
  | .tensor a b, _, ℓ, h => h.elim
      (fun h => let ⟨L, v, h⟩ := exists_literalAt a _ ℓ h; ⟨L, v, .inl h⟩)
      (fun h => let ⟨L, v, h⟩ := exists_literalAt b _ ℓ h; ⟨L, v, .inr h⟩)
  | .par a b, _, ℓ, h => h.elim
      (fun h => let ⟨L, v, h⟩ := exists_literalAt a _ ℓ h; ⟨L, v, .inl h⟩)
      (fun h => let ⟨L, v, h⟩ := exists_literalAt b _ ℓ h; ⟨L, v, .inr h⟩)

theorem literalAt_dual : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LiteralAt C w ℓ L v → LiteralAt C.dual w ℓ L.dual v
  | .atom _, _, _, _, _, ⟨rfl, h₁, h₂⟩ => ⟨rfl, h₁, h₂⟩
  | .negAtom _, _, _, _, _, ⟨rfl, h₁, h₂⟩ => ⟨rfl, h₁, h₂⟩
  | .tensor _ _, _, _, _, _, h =>
      h.elim (fun h => .inl (literalAt_dual h)) (fun h => .inr (literalAt_dual h))
  | .par _ _, _, _, _, _, h =>
      h.elim (fun h => .inl (literalAt_dual h)) (fun h => .inr (literalAt_dual h))

/-- **A sign map with the leaf signs gives each leaf the sign of its literal.** -/
theorem eq_literalSign_of_literalAt {σ : StableSite → Bool} : ∀ {C : Formula} {w : SequentVertex},
    HasLeafSigns σ C w →
    ∀ {ℓ : StableSite} {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v → σ ℓ = literalSign L
  | .atom _, _, h, _, _, _, ⟨rfl, _, rfl⟩ => h
  | .negAtom _, _, h, _, _, _, ⟨rfl, _, rfl⟩ => h
  | .tensor _ _, _, ⟨ha, hb⟩, _, _, _, h =>
      h.elim (eq_literalSign_of_literalAt ha) (eq_literalSign_of_literalAt hb)
  | .par _ _, _, ⟨ha, hb⟩, _, _, _, h =>
      h.elim (eq_literalSign_of_literalAt ha) (eq_literalSign_of_literalAt hb)

/-- **Every payload of the leaf's literal appears in some witness**, up to a renaming of its
variables (joins rename the two sides apart). -/
theorem exists_formulaWitness_literalAt {σ : StableSite → Bool} : ∀ (C : Formula)
    (w : SequentVertex), HasLeafSigns σ C w →
    ∀ {ℓ : StableSite} {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v →
      ∀ w', PlainTerm w' → interp L v (oneRay (literalSign L) ℓ w') →
        ∃ W G k p f, FormulaWitness C w W G ∧
          W.rayRef k p = some (siteRay (literalSign L) ℓ (Term.rename f w'))
  | .atom i, w, _, _, _, _, ⟨rfl, rfl, rfl⟩, w', pw, mw =>
      ⟨_, _, 0, 0, fun x => x, ⟨rfl, w', pw, mw, rfl⟩, by
        rw [show Term.rename (fun x => x) w' = w' from Term.rename_id w']; rfl⟩
  | .negAtom i, w, _, _, _, _, ⟨rfl, rfl, rfl⟩, w', pw, mw =>
      ⟨_, _, 0, 0, fun x => x, ⟨rfl, w', pw, mw, rfl⟩, by
        rw [show Term.rename (fun x => x) w' = w' from Term.rename_id w']; rfl⟩
  | .tensor a b, w, ⟨ha, hb⟩, _, _, _, h, w', pw, mw => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt a _ ha h w' pw mw
        obtain ⟨G₂, h₂⟩ := (interface_interp_of_hasLeafSigns b _ hb).base
        exact ⟨_, _, 2 * k, p, f, ⟨W₁, G₁, G₂, G₂, hw, h₂, rfl, rfl⟩,
          ProofStructure.rayRef_even hr⟩
      · obtain ⟨W₂, G₂, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt b _ hb h w' pw mw
        obtain ⟨G₁, h₁⟩ := (interface_interp_of_hasLeafSigns a _ ha).base
        exact ⟨_, _, 2 * k + 1, p, f, ⟨G₁, G₁, W₂, G₂, h₁, hw, rfl, rfl⟩, rayRef_odd hr⟩
  | .par a b, w, ⟨ha, hb⟩, _, _, _, h, w', pw, mw => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt a _ ha h w' pw mw
        obtain ⟨G₂, h₂⟩ := (interface_interp_of_hasLeafSigns b _ hb).base
        obtain ⟨b', hb'⟩ := ((interface_interp_of_hasLeafSigns b _ hb).generic h₂).2.exists_isSome
          (SitePartition.formulaSites_nonempty b _)
        have hk : (G₁ k).isSome := ((((interface_interp_of_hasLeafSigns a _ ha).member hw).2.2).occ
          k).mp (RawConstellation.isSome_of_rayRef hr)
        refine ⟨_, _, 2 * k, p, fun x => evenVar (f x),
          ⟨W₁, G₁, G₂, G₂, k, b', hw, h₂, hk, hb', rfl, rfl⟩, ?_⟩
        rw [rayRef_joinedUnion_joined_left hb' hr, rename_siteRay, Term.rename_comp]
        rfl
      · obtain ⟨W₂, G₂, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt b _ hb h w' pw mw
        obtain ⟨G₁, h₁⟩ := (interface_interp_of_hasLeafSigns a _ ha).base
        obtain ⟨a', ha'⟩ := ((interface_interp_of_hasLeafSigns a _ ha).generic h₁).2.exists_isSome
          (SitePartition.formulaSites_nonempty a _)
        have hk : (G₂ k).isSome := ((((interface_interp_of_hasLeafSigns b _ hb).member hw).2.2).occ
          k).mp (RawConstellation.isSome_of_rayRef hr)
        refine ⟨_, _, 2 * a', starSize G₁ a' + p, fun x => oddVar (f x),
          ⟨G₁, G₁, W₂, G₂, a', k, h₁, hw, ha', hk, rfl, rfl⟩, ?_⟩
        rw [rayRef_joinedUnion_joined_right ha' hr, rename_siteRay, Term.rename_comp]
        rfl

/-- **Forcing at a leaf**: a test's ray at `ℓ` unifies with every payload that the leaf's literal
admits for its members. -/
theorem unifiable_of_literalAt (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : tests C w T) {ℓ : StableSite} {L : Formula} {v : SequentVertex}
    (h : LiteralAt C w ℓ L v) {w' : Term signature} (pw : PlainTerm w')
    (mw : interp L v (oneRay (literalSign L) ℓ w')) {k p : Nat} {t : Term signature}
    (ht : T.rayRef k p = some (siteRay (!leafSign C w ℓ) ℓ t)) : Unifiable w' t := by
  have hp : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
  have I := interface_interp C w
  have hpre := (I.test_facts hT).1
  obtain ⟨W', G, k₀, p₀, f, hw, hr⟩ := exists_formulaWitness_literalAt C w hp h w' pw mw
  rw [← eq_literalSign_of_literalAt hp h] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.payloadChange hw hr
  obtain ⟨mG, gG⟩ := I.generic hw
  exact unifiable_of_rename (unifiable_of_payloadChange gG hpre (hT.2 G mG) vW oW (hT.2 W mW) ht)

/-- **At a positive leaf, right-sign pairs unify.** -/
theorem unifiable_rightSign_pair_atom (C : Formula) (w : SequentVertex)
    {T M : RawConstellation signature} (hT : tests C w T) (hM : interp C w M) {ℓ : StableSite}
    {i : Nat} {v : SequentVertex} (h : LiteralAt C w ℓ (.atom i) v) {k p k' p' : Nat}
    {t s : Term signature} (ht : T.rayRef k p = some (siteRay false ℓ t))
    (hs : M.rayRef k' p' = some (siteRay true ℓ s)) : Unifiable t s := by
  have hσ : leafSign C w ℓ = true := by
    rw [leafSign, isNegativeLeaf_of_literalAt h]; rfl
  have hℓv : ℓ = .address v := by
    clear hT hM ht hs hσ
    induction C generalizing w with
    | atom j => obtain ⟨-, rfl, rfl⟩ := h; rfl
    | negAtom j => obtain ⟨e, -, -⟩ := h; cases e
    | tensor a b iha ihb => exact h.elim (iha _) (ihb _)
    | par a b iha ihb => exact h.elim (iha _) (ihb _)
  -- the test's payload is a test payload of `Xᵢ`
  have hti : Unifiable (dot (indexTerm i) X) t :=
    unifiable_of_literalAt C w hT h (plainTerm_indexX i)
      (show basis i (.address v) (oneRay true ℓ (dot (indexTerm i) X)) by
        rw [hℓv]; exact generators_mem _ (.inr rfl))
      (show T.rayRef k p = some (siteRay (!leafSign C w ℓ) ℓ t) by rw [hσ]; exact ht)
  have pt : PlainTerm t := (hT.1.2.rayRef_siteRay ht).1
  -- so the payload change of the test with payload `t` forces the member's payload
  have hM' : tests C.dual w M := by rw [tests_dual]; exact hM
  have hd := literalAt_dual h
  have := unifiable_of_literalAt C.dual w hM' hd pt
    (show neg (addressSite v) (basis i (.address v)) (oneRay false ℓ t) by
      rw [hℓv]; exact oneRay_test pt hti.symm)
    (show M.rayRef k' p' = some (siteRay (!leafSign C.dual w ℓ) ℓ s) by
      rw [leafSign_dual C w (formulaSites_of_literalAt h), hσ]; exact hs)
  exact this

/-- **Right-sign pairs unify**: for every test `T` and member `M` of `C` at `w` and every leaf
`ℓ`, `T`'s ray of the test sign and `M`'s ray of the member sign at `ℓ` unify. -/
theorem unifiable_rightSign_pair (C : Formula) (w : SequentVertex)
    {T M : RawConstellation signature} (hT : tests C w T) (hM : interp C w M) {ℓ : StableSite}
    (hℓ : formulaSites C w ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!leafSign C w ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (leafSign C w ℓ) ℓ s)) : Unifiable t s := by
  obtain ⟨L, v, h⟩ := exists_literalAt C w ℓ hℓ
  rcases atom_or_negAtom_of_literalAt h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hσ : leafSign C w ℓ = true := by rw [leafSign, isNegativeLeaf_of_literalAt h]; rfl
    rw [hσ] at ht hs
    exact unifiable_rightSign_pair_atom C w hT hM h ht hs
  · have hσ : leafSign C w ℓ = false := by rw [leafSign, isNegativeLeaf_of_literalAt h]; rfl
    rw [hσ] at ht hs
    have hT' : interp C.dual w T := by rw [interp_dual]; exact hT
    have hM' : tests C.dual w M := by rw [tests_dual]; exact hM
    exact (unifiable_rightSign_pair_atom C.dual w hM' hT' (literalAt_dual h) hs ht).symm

end RightLinks

/-! ## The union of a member and a test: a tree -/

section Pairs

variable {C : Formula} {w : SequentVertex} {T M : RawConstellation signature}

/-- **A member of `C` is a test of `C^⊥`** (`tests_dual`): a test side for the negated member
signs, its star partition in `W(C^⊥)^⊥`, every star holding a ray of the member sign. -/
theorem member_facts (hM : interp C w M) {N : Nat} (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) :
    TestSide M (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      Orth N (Wit C.dual w) (starPartition M (leafSign C w)) ∧
        ∀ k, (M k).isSome → ∃ ℓ, HoldsSite M (leafSign C w) k ℓ := by
  have hM' : neg (formulaSites C.dual w) (interp C.dual w) M := by
    rw [show neg (formulaSites C.dual w) (interp C.dual w) = tests C.dual w from rfl, tests_dual]
    exact hM
  have hN' : ∀ ℓ, formulaSites C.dual w ℓ → ℓ.key < N := by
    rw [SitePartition.sites_dual]; exact hN
  have hpre :=
    ((interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).test_facts hM').1
  rw [SitePartition.sites_dual] at hpre
  have ho := tests_starPartition_orth (hasLeafSigns_dual C w) hN' hM'
  rw [not_not_leafSign] at ho
  refine ⟨hpre, ho, fun k hk => ?_⟩
  have := tests_holdsSite (hasLeafSigns_dual C w) hM' hk
  rwa [not_not_leafSign] at this

/-- **The links of `M ⊎ T`** are the pairs of `M`'s ray of the member sign and `T`'s ray of the
test sign at one site. Same-side pairs do not unify (`TestSide.free`); a test's member-sign ray
and a member's test-sign ray never coexist (`no_wrongSign_pair`). -/
theorem member_test_links (hT : tests C w T) (hM : interp C w M)
    (hpM : TestSide M (formulaSites C w) (fun ℓ => !leafSign C w ℓ)) {a b : Nat × Nat}
    (h : (M.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', M.rayRef k p = some (siteRay (leafSign C w ℓ) ℓ t) ∧
      T.rayRef k' p' = some (siteRay (!leafSign C w ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  have hpT : TestSide T (formulaSites C w) (leafSign C w) :=
    ((interface_interp C w).test_facts hT).1
  have hU : Located (formulaSites C w) (M.disjointUnion T) := (hT.2 M hM).1.2
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t₁, t₂, hℓ, -, -, -, rfl, rfl, hu⟩ := dual_located (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Mfree : ∀ {k p k' p' : Nat} {t s : Term signature},
      M.rayRef k p = some (siteRay (leafSign C w ℓ) ℓ t) →
        M.rayRef k' p' = some (siteRay (!leafSign C w ℓ) ℓ s) → ¬ Unifiable t s :=
    fun h1 h2 => hpM.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = leafSign C w ℓ ∨ c = !leafSign C w ℓ := by
    cases c <;> cases leafSign C w ℓ <;> simp
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy <;> rcases hc with rfl | rfl
  · exact (Mfree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Mfree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (no_wrongSign_pair C w hT hM hℓ hy hx).elim
  · exact (no_wrongSign_pair C w hT hM hℓ hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (hpT.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (hpT.free hx hy hu).elim

/-- **`M ⊎ T` is a site-matched union**, of the member signs on `M` and the test signs on `T`;
its links unify (`unifiable_rightSign_pair`). -/
theorem member_test_siteMatched (hT : tests C w T) (hM : interp C w M)
    (hpM : TestSide M (formulaSites C w) (fun ℓ => !leafSign C w ℓ)) {N : Nat}
    (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) :
    SiteMatched M T (leafSign C w) (fun ℓ => !leafSign C w ℓ) N where
  uniqueA := ⟨fun h h' => hpM.uniq (by rw [Bool.not_not]; exact h) (by rw [Bool.not_not]; exact h')⟩
  uniqueB := ⟨((interface_interp C w).test_facts hT).1.uniq⟩
  links := fun h => member_test_links hT hM hpM h
  dual := fun {ℓ _ _ _ _ _ _} hs ht => by
    have hℓ := (hpM.loc.rayRef_siteRay hs).2
    exact dual_siteRay_not_right (hpM.loc.rayRef_siteRay hs).1
      (((interface_interp C w).test_facts hT).1.loc.rayRef_siteRay ht).1
      (unifiable_rightSign_pair C w hT hM hℓ ht hs).symm
  keyA := fun ⟨_, _, h⟩ => hN _ (hpM.loc.rayRef_siteRay h).2
  keyB := fun ⟨_, _, h⟩ => hN _ (((interface_interp C w).test_facts hT).1.loc.rayRef_siteRay h).2

/-- **The link graph of `M ⊎ T` is a tree containing every star**, for every test `T` and member
`M` of every formula `C` at `w`, in `𝒰ᵒ`. The star partitions of `T` and of `M` lie in `W(C)^⊥`
and `W(C^⊥)^⊥` (`tests_starPartition_orth`, `member_facts`), so they make a tree
(`SitePartition.partition_tree`); the tree comes down to `M ⊎ T` (`SiteMatched.dependencyAcyclic`,
`SiteMatched.linkReach`), every star holding a site. -/
theorem member_test_tree (C : Formula) (w : SequentVertex) (hT : tests C w T)
    (hM : interp C w M) :
    DependencyAcyclic (M.disjointUnion T) selectStable ∧
      ∀ o o' : (M.disjointUnion T).Occurrence,
        (M.disjointUnion T).LinkReach selectStable o.val o'.val := by
  obtain ⟨N, hN⟩ := SitePartition.keys_bounded C w
  have hσ : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
  have hpT : TestSide T (formulaSites C w) (leafSign C w) :=
    ((interface_interp_of_hasLeafSigns C w hσ).test_facts hT).1
  have oT : Orth N (Wit C w) (starPartition T (fun ℓ => !leafSign C w ℓ)) :=
    tests_starPartition_orth hσ hN hT
  have sT : ∀ k, (T k).isSome → ∃ ℓ, HoldsSite T (fun ℓ => !leafSign C w ℓ) k ℓ := fun _ hk =>
    tests_holdsSite hσ hT hk
  obtain ⟨hpM, oM, sM⟩ := member_facts hM hN
  have H := member_test_siteMatched hT hM hpM hN
  have hne : ∃ ℓ, Dom (starPartition T (fun ℓ => !leafSign C w ℓ))
      (starPartition M (leafSign C w)) ℓ := by
    obtain ⟨⟨o, ho⟩⟩ := (hT.2 M hM).2.nonempty
    simp only [RawConstellation.disjointUnion] at ho
    split at ho
    · obtain ⟨ℓ, hℓ⟩ := sM _ ho
      exact ⟨ℓ, .inr (starPartition_self hℓ)⟩
    · obtain ⟨ℓ, hℓ⟩ := sT _ ho
      exact ⟨ℓ, .inl (starPartition_self hℓ)⟩
  have ht := (partition_tree hN (isPart_starPartition H.uniqueB) (isPart_starPartition H.uniqueA)
    (fun _ h => hpT.loc.mem_of_starPartition h) (fun _ h => hpM.loc.mem_of_starPartition h) oT
    oM hne).symm
  exact ⟨H.dependencyAcyclic ht.forest, H.linkReach ht.connected sM sT⟩

end Pairs

end TranscendentalSyntax.MLL.LocalisedStellar
