import Experiments.LocalisedStellar.LinearSector

/-!
# The localised stellar model: colour trees, and the linear members cut out by tests

**The colour tree** `T_{W,c}` (`colourTree Θ W N c`), for a member `W` of the dual witness family
of `Θ` (`DualWitFamily`) and a colouring `c` of the leaves by `l` and `r`: one star per block of
`W` (indexed as in the library's `SitePartition.blockStars`), with, at the position `ℓ.key` of each
leaf `ℓ` of the block, the ray of the tests' sign at `ℓ` with the constant `c ℓ` for payload, and
the plain padding `X` at the other positions. Its star partition for the tests' signs is `W`
(`starPartition_colourTree`). It is an object of the model, not a test of the placement: it is
defined from the placement and the colouring only.

**Orthogonality to a colour test** (`orthogonal_colourTreeTest_iff_split`). For every sign-tested
`Φ`, the union of `E Φ` and `T_{W,c}` is acyclic and connected (its links are `G(P, W)`, a tree by
condition (e) of `E Φ`), so it has one class exactly when one substitution per star solves its
links, which is exactly when every class of `E Φ` is `c`-constant. With the blank star added, `Φ`
passes `blank ⊎ T_{W,c}` exactly when some class of `E Φ` is not `c`-constant (`SplitBy`). The
colour tests are in the universe of the leaves (`colourTreeTest_universe`).

**M2.4: the linear members, cut out by colour tests.** A colouring is charged (`Charged`) when, at
some atom, some colour has not as many positive leaves as negative ones. The colour tests of
linearity (`linTests`) are `blank ⊎ T_{W,c}` for every member `W` of the dual witness family, every
bound `N` of the keys of the leaves and every charged colouring `c`; they are defined from the
placement alone.
- A linear member passes them (`linMember_orthogonal_linTests`): in a linear member with no class
  split by `c`, every colour has charge zero at every atom (`not_charged_of_unsplit`).
- A sign-tested member that is not linear fails one (`exists_linTest_not_orthogonal`): the
  colouring of one of its non-linear classes is charged (`charged_classColouring`) and splits no
  class (`not_split_classColouring`).
- So the linear members are the sign-tested members that pass the colour tests of linearity
  (`linMember_iff`), the orthogonal of the placement's tests, the sign test and the colour tests
  of linearity (`linMember_eq_neg`), and their own biorthogonal (`linMember_biorthogonal`), in the
  universe of the leaves.

This characterises linearity by tests; it does not derive it: the colour tests restate linearity
in dual form.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearSector`, `LocalisedStellar.VariableMembers`, `LocalisedStellar.SignTest`,
`LocalisedStellar.ColourTests` and `LocalisedStellar.TestFrames`, through their theorems; item 1
[H3]: a tree of stars whose links one substitution per star solves has exactly one correct
saturated class (the main library's `singleClass_of_solvedTreeBySubstitutions`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearTests.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- not ported, as no promoted result uses it: `linMember_iff_neg`, the linear members as the
  sign-tested members in the orthogonal of the colour tests of linearity;
- the docstrings of `orthogonal_colourTreeTest_iff_split` and of its section no longer cite the
  research notes' labels for the fact; the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Orth DualWitFamily blockIndex siteOf siteOf_key canon_spec
  rel_of_blockIndex blockIndex_eq dualWitFamily_basic)

open Classical

/-! ## The colour tree -/

section ColourTree

variable {Θ : Placement} {W : Part} {N : Nat} {c : StableSite → Branch}

/-- **The star of the block with index `m`**: at the position `ℓ.key` of each leaf `ℓ` of the
block, the ray of the tests' sign with the constant `c ℓ`; the plain padding `X` elsewhere. -/
noncomputable def colourTreeStar (Θ : Placement) (W : Part) (N : Nat) (c : StableSite → Branch)
    (m : Nat) : RawStar signature :=
  ⟨N, fun i => if W (siteOf i.val) (siteOf i.val) ∧ blockIndex W (siteOf i.val) = m ∧
      (siteOf i.val).key = i.val then
    siteRay (!placedSign Θ (siteOf i.val)) (siteOf i.val) (branchTerm (c (siteOf i.val))) else X⟩

/-- **The colour tree `T_{W,c}`**: one star per block of `W`. -/
noncomputable def colourTree (Θ : Placement) (W : Part) (N : Nat) (c : StableSite → Branch) :
    RawConstellation signature :=
  fun m => if ∃ ℓ, W ℓ ℓ ∧ blockIndex W ℓ = m then some (colourTreeStar Θ W N c m) else none

theorem colourTree_isSome {m : Nat} :
    (colourTree Θ W N c m).isSome ↔ ∃ ℓ, W ℓ ℓ ∧ blockIndex W ℓ = m := by
  unfold colourTree
  by_cases h : ∃ ℓ, W ℓ ℓ ∧ blockIndex W ℓ = m
  · simp only [h, ↓reduceIte, Option.isSome_some]
  · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

/-- **The ray of a leaf**, at its block's star and its key. -/
theorem colourTree_ray {ℓ : StableSite} (hl : W ℓ ℓ) (hN : ℓ.key < N) :
    (colourTree Θ W N c).rayRef (blockIndex W ℓ) ℓ.key =
      some (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ))) := by
  have h : ∃ ℓ', W ℓ' ℓ' ∧ blockIndex W ℓ' = blockIndex W ℓ := ⟨ℓ, hl, rfl⟩
  unfold RawConstellation.rayRef colourTree
  simp only [h, ↓reduceIte, colourTreeStar, hN, ↓reduceDIte, siteOf_key, hl, true_and]

/-- **Every ray is the padding or the ray of a leaf**, at its block's star and its key. -/
theorem colourTree_rayRef {m i : Nat} {x : Term signature}
    (h : (colourTree Θ W N c).rayRef m i = some x) :
    x = X ∨ ∃ ℓ, W ℓ ℓ ∧ m = blockIndex W ℓ ∧ i = ℓ.key ∧
      x = siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)) := by
  unfold RawConstellation.rayRef colourTree at h
  by_cases hm : ∃ ℓ, W ℓ ℓ ∧ blockIndex W ℓ = m
  · simp only [hm, ↓reduceIte, colourTreeStar] at h
    by_cases hi : i < N
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at h
      split at h
      · rename_i hc
        exact .inr ⟨siteOf i, hc.1, hc.2.1.symm, hc.2.2.symm, h.symm⟩
      · exact .inl h.symm
    · simp only [hi, ↓reduceDIte, reduceCtorEq] at h
  · simp only [hm, ↓reduceIte, reduceCtorEq] at h

/-- **A site ray of the colour tree** is the ray of a leaf, at its block's star and its key. -/
theorem colourTree_siteRay {m i : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (colourTree Θ W N c).rayRef m i = some (siteRay b ℓ t)) :
    W ℓ ℓ ∧ m = blockIndex W ℓ ∧ i = ℓ.key ∧ b = !placedSign Θ ℓ ∧ t = branchTerm (c ℓ) := by
  rcases colourTree_rayRef h with e | ⟨ℓ', hl, hm, hi, e⟩
  · have hp : PlainTerm (siteRay b ℓ t) := by rw [e]; exact PlainTerm.var 0
    exact absurd hp siteRay_not_plain
  · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
    exact ⟨hl, hm, hi, rfl, rfl⟩

variable (hΘ : PlacedApart Θ) (hW : DualWitFamily Θ W)
  (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hΘ hW hN in
/-- **The colour tree has bounded support**: a block's index is the key of a leaf. -/
theorem colourTree_supportBelow : (colourTree Θ W N c).SupportBelow N := fun m hm => by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  obtain ⟨-, hd, -⟩ := dualWitFamily_basic hΘ hW
  exact hN _ (hd _ (IsPart.left (dualWitFamily_basic hΘ hW).1 (canon_spec hl)))

include hΘ hW in
/-- **The colour tree is located at the leaves.** -/
theorem colourTree_located : Located (placedSites Θ) (colourTree Θ W N c) := by
  intro m i x hx
  rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
  · exact .inr (PlainTerm.var 0)
  · exact .inl ⟨_, _, _, (dualWitFamily_basic hΘ hW).2.1 ℓ hl, plainTerm_branchTerm _, rfl⟩

include hΘ hW in
/-- **The colour tree is a test side**: one ray of the tests' sign at each leaf, and none of the
members' sign. -/
theorem colourTree_testSide :
    TestSide (colourTree Θ W N c) (placedSites Θ) (placedSign Θ) where
  loc := colourTree_located hΘ hW
  uniq := fun {ℓ k p k' p' t t'} h h' => by
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h'
    rfl
  free := fun {ℓ k p k' p' t s} _ h' => by
    obtain ⟨-, -, -, e, -⟩ := colourTree_siteRay h'
    cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e

include hN in
/-- **A leaf is held by its block's star, and by no other.** -/
theorem holdsSite_colourTree_iff (hd : ∀ ℓ, W ℓ ℓ → placedSites Θ ℓ) {m : Nat} {ℓ : StableSite} :
    HoldsSite (colourTree Θ W N c) (fun ℓ => !placedSign Θ ℓ) m ℓ ↔
      W ℓ ℓ ∧ m = blockIndex W ℓ := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hl, rfl, -⟩ := colourTree_siteRay h
    exact ⟨hl, rfl⟩
  · rintro ⟨hl, rfl⟩
    exact ⟨ℓ.key, _, colourTree_ray hl (hN ℓ (hd ℓ hl))⟩

include hΘ hW hN in
/-- **The star partition of the colour tree is `W`.** -/
theorem starPartition_colourTree :
    starPartition (colourTree Θ W N c) (fun ℓ => !placedSign Θ ℓ) = W := by
  obtain ⟨hP, hd, -⟩ := dualWitFamily_basic hΘ hW
  funext x y
  apply propext
  rw [starPartition]
  constructor
  · rintro ⟨m, hx, hy⟩
    obtain ⟨hlx, rfl⟩ := (holdsSite_colourTree_iff hN hd).mp hx
    obtain ⟨hly, e⟩ := (holdsSite_colourTree_iff hN hd).mp hy
    exact rel_of_blockIndex hP hlx hly e
  · intro hxy
    exact ⟨blockIndex W x, (holdsSite_colourTree_iff hN hd).mpr ⟨hP.left hxy, rfl⟩,
      (holdsSite_colourTree_iff hN hd).mpr ⟨hP.right hxy, blockIndex_eq hP hxy⟩⟩

include hΘ hW hN in
/-- **Every star of the colour tree holds a leaf.** -/
theorem colourTree_holds {m : Nat} (hm : (colourTree Θ W N c m).isSome) :
    ∃ ℓ, HoldsSite (colourTree Θ W N c) (fun ℓ => !placedSign Θ ℓ) m ℓ := by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  exact ⟨ℓ, (holdsSite_colourTree_iff hN (dualWitFamily_basic hΘ hW).2.1).mpr ⟨hl, rfl⟩⟩

end ColourTree

/-! ## The colour tree beside a member's erased form -/

section Union

variable {Θ : Placement} {W : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ : RawConstellation signature}

/-- **A class of `Ψ` split by `c`**: two rays of one star with one variable, at leaves of different
colours. -/
def SplitBy (c : StableSite → Branch) (Ψ : RawConstellation signature) : Prop :=
  ∃ (k p p' : Nat) (b b' : Bool) (ℓ ℓ' : StableSite) (z : Nat),
    Ψ.rayRef k p = some (siteRay b ℓ (.var z)) ∧ Ψ.rayRef k p' = some (siteRay b' ℓ' (.var z)) ∧
      c ℓ ≠ c ℓ'

/-- The rays of a constellation satisfying (a) and (b) are site rays with variables. -/
theorem variableSide_varRays (hv : VariableSide Θ Ψ) {k p : Nat} {x : Term signature}
    (hx : Ψ.rayRef k p = some x) : ∃ b ℓ z, x = siteRay b ℓ (.var z) := by
  obtain ⟨ℓ, w, -, -, rfl⟩ := hv.side.isSiteRay hx
  obtain ⟨z, rfl⟩ := hv.vars hx
  exact ⟨_, ℓ, z, rfl⟩

variable (hΘ : PlacedApart Θ) (hW : DualWitFamily Θ W)
  (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hΘ hW hN in
/-- **The frame of a member's erased form and a colour tree**: site-matched, acyclic and connected
(its links are `G(P, W)`, a tree by condition (e)), with at most one partner and bounded
support. -/
theorem frame_colourTree_facts (hv : VariableSide Θ Ψ) :
    SiteMatched Ψ (colourTree Θ W N c) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N ∧
      DependencyAcyclic (frame Ψ (colourTree Θ W N c)) selectStable ∧
      (∀ o o' : (frame Ψ (colourTree Θ W N c)).Occurrence,
        (frame Ψ (colourTree Θ W N c)).LinkReach selectStable o.val o'.val) ∧
      (frame Ψ (colourTree Θ W N c)).AtMostOnePartner selectStable ∧
      ∃ M, (frame Ψ (colourTree Θ W N c)).SupportBelow M := by
  have pT := colourTree_testSide (c := c) (N := N) hΘ hW
  have H := siteMatched_of_varPayloads hv.side (variableSide_varRays hv) pT hN
  have t : Tree N (starPartition Ψ (placedSign Θ))
      (starPartition (colourTree Θ W N c) fun ℓ => !placedSign Θ ℓ) := by
    rw [starPartition_colourTree hΘ hW hN]
    exact (hv.tree N hN W hW).symm
  obtain ⟨M, hM⟩ := hv.support
  exact ⟨H, H.dependencyAcyclic t.forest,
    H.linkReach t.connected hv.holds (fun _ hm => colourTree_holds hΘ hW hN hm),
    frame_atMostOnePartner hv.side pT,
    ⟨_, ProofStructure.supportBelow_disjointUnion hM (colourTree_supportBelow hΘ hW hN)⟩⟩

/-- **A leaf carrying a variable in a star**, chosen. -/
noncomputable def chosenLeaf (Ψ : RawConstellation signature) (k z : Nat) : StableSite :=
  Classical.epsilon fun ℓ => ∃ p b, Ψ.rayRef k p = some (siteRay b ℓ (.var z))

theorem chosenLeaf_spec {k p z : Nat} {b : Bool} {ℓ : StableSite}
    (h : Ψ.rayRef k p = some (siteRay b ℓ (.var z))) :
    ∃ p' b', Ψ.rayRef k p' = some (siteRay b' (chosenLeaf Ψ k z) (.var z)) :=
  Classical.epsilon_spec (p := fun ℓ => ∃ p b, Ψ.rayRef k p = some (siteRay b ℓ (.var z)))
    ⟨ℓ, p, b, h⟩

/-- **The substitution of an unsplit member and a colour tree**: in the member's star `k`, the
variable `z` takes the colour of its chosen leaf; the colour tree's stars are ground. -/
noncomputable def unsplitSubst (Ψ : RawConstellation signature) (c : StableSite → Branch) :
    Nat → Nat → Term signature :=
  fun n z => if n % 2 = 0 then branchTerm (c (chosenLeaf Ψ (n / 2) z)) else .var z

include hΘ hW hN in
/-- **An unsplit member and a colour tree have one class**: one substitution per star solves the
links, and the union is a tree. -/
theorem frame_colourTree_singleClass (hv : VariableSide Θ Ψ) (hne : ∃ k, (Ψ k).isSome)
    (hs : ¬ SplitBy c Ψ) : (frame Ψ (colourTree Θ W N c)).SingleClass selectStable := by
  obtain ⟨H, hac, hreach, hone, M, hsupp⟩ := frame_colourTree_facts (c := c) hΘ hW hN hv
  have κ_even : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat},
      Ψ.rayRef k p = some (siteRay b ℓ (.var z)) →
        unsplitSubst Ψ c (2 * k) z = branchTerm (c ℓ) := by
    intro k p b ℓ z hr
    obtain ⟨p', b', hr'⟩ := chosenLeaf_spec hr
    have e : c (chosenLeaf Ψ k z) = c ℓ :=
      Classical.byContradiction fun hne' => hs ⟨k, p', p, b', b, _, ℓ, z, hr', hr, hne'⟩
    show (if 2 * k % 2 = 0 then branchTerm (c (chosenLeaf Ψ (2 * k / 2) z)) else .var z) = _
    rw [ite_eq_left (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega, e]
  have κ_odd : ∀ k, unsplitSubst Ψ c (2 * k + 1) = Term.var := fun k => by
    funext z
    show (if (2 * k + 1) % 2 = 0 then _ else Term.var z) = _
    rw [ite_eq_right (show ¬ (2 * k + 1) % 2 = 0 by omega)]
  have hκ : (frame Ψ (colourTree Θ W N c)).LinksSolvedBySubstitutions selectStable
      (unsplitSubst Ψ c) := by
    intro i j r s hd
    have hl : (frame Ψ (colourTree Θ W N c)).LinkedRefs selectStable (i, r.index.val)
        (j, s.index.val) := ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
    obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, hab⟩ := H.links hl
    obtain ⟨b₀, ℓ₀, z, e₀⟩ := variableSide_varRays hv hA
    obtain ⟨-, -, rfl⟩ := siteRay_inj e₀
    obtain ⟨-, -, -, -, rfl⟩ := colourTree_siteRay hB
    have hrA : (frame Ψ (colourTree Θ W N c)).rayRef (2 * k) p =
        some (siteRay (placedSign Θ ℓ) ℓ (.var z)) := ProofStructure.rayRef_even hA
    have hrB : (frame Ψ (colourTree Θ W N c)).rayRef (2 * k' + 1) p' =
        some (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ))) := rayRef_odd hB
    have side : ∀ {a : Nat} {q : IndexedRay (frame Ψ (colourTree Θ W N c)) a} {n m : Nat}
        {x : Term signature}, (a, q.index.val) = (n, m) →
          (frame Ψ (colourTree Θ W N c)).rayRef n m = some x → a = n ∧ q.value = x := by
      intro a q n m x e hx
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, hm⟩ := e
      have := q.rayRef_eq
      rw [hm, hx] at this
      exact ⟨rfl, (Option.some.inj this).symm⟩
    have value : Term.subst (unsplitSubst Ψ c (2 * k))
        (Term.underlying (siteRay (placedSign Θ ℓ) ℓ (.var z))) =
        Term.subst (unsplitSubst Ψ c (2 * k' + 1))
          (Term.underlying (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)))) := by
      rw [subst_underlying_siteRay _ _ _ (PlainTerm.var z),
        subst_underlying_siteRay _ _ _ (plainTerm_branchTerm _), κ_odd, subst_branchTerm]
      show Term.app _ (fun _ => unsplitSubst Ψ c (2 * k) z) = _
      rw [κ_even hA]
    rcases hab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · obtain ⟨hi, hrv⟩ := side e₁ hrA
      obtain ⟨hj, hsv⟩ := side e₂ hrB
      have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k) := by rw [hi]
      have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k' + 1) := by rw [hj]
      rw [hrv, hsv, ei, ej]
      exact value
    · obtain ⟨hi, hrv⟩ := side e₁ hrB
      obtain ⟨hj, hsv⟩ := side e₂ hrA
      have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k' + 1) := by rw [hi]
      have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k) := by rw [hj]
      rw [hrv, hsv, ei, ej]
      exact value.symm
  obtain ⟨k, hk⟩ := hne
  have ho : ((frame Ψ (colourTree Θ W N c)) (2 * k)).isSome := by
    show (Ψ.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact hk
  exact singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho⟩⟩ hreach hκ

include hΘ hW hN in
/-- **A split member and a colour tree have no class**: a class would solve the links of the star
of the split class with one substitution, sending its variable to two colours. -/
theorem frame_colourTree_noClass (hv : VariableSide Θ Ψ) (hs : SplitBy c Ψ) :
    (frame Ψ (colourTree Θ W N c)).NoClass selectStable := by
  obtain ⟨H, -, hreach, hone, -⟩ := frame_colourTree_facts (c := c) hΘ hW hN hv
  obtain ⟨k, p, p', b, b', ℓ, ℓ', z, h₁, h₂, hc⟩ := hs
  intro d
  have hk : ((frame Ψ (colourTree Θ W N c)) (2 * k)).isSome := by
    show (Ψ.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact RawConstellation.isSome_of_rayRef h₁
  obtain ⟨o, rfl, α, hα⟩ := exists_centre_substitution hone d (fun o => o = 2 * k)
    (fun o' => ⟨2 * k, rfl, hreach o' ⟨_, hk⟩⟩)
  have colour : ∀ {q : Nat} {b₀ : Bool} {ℓ₀ : StableSite},
      Ψ.rayRef k q = some (siteRay b₀ ℓ₀ (.var z)) → α z = branchTerm (c ℓ₀) := by
    intro q b₀ ℓ₀ hq
    obtain ⟨-, hℓ₀, rfl⟩ := hv.side.rayRef_siteRay hq
    have hl : W ℓ₀ ℓ₀ := (dualWitFamily_basic hΘ hW).2.2 ℓ₀ hℓ₀
    have hT := colourTree_ray (Θ := Θ) (c := c) hl (hN ℓ₀ hℓ₀)
    obtain ⟨β, e⟩ := hα q _ _ _ _ (ProofStructure.rayRef_even hq) (rayRef_odd hT)
      (H.dual hq hT)
    have := subst_underlying_siteRay_inj (PlainTerm.var z) (plainTerm_branchTerm _) e
    rwa [subst_branchTerm] at this
  exact hc (branchTerm_injective ((colour h₁).symm.trans (colour h₂)))

end Union

/-! ## Orthogonality to `blank ⊎ T_{W,c}` -/

section Orthogonality

variable {Θ : Placement} {W : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ Φ : RawConstellation signature}

variable (hΘ : PlacedApart Θ) (hW : DualWitFamily Θ W)
  (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hΘ hW hN in
/-- **Orthogonality to the colour test of `W` and `c` is no class beside the colour tree**, for a
constellation satisfying (a), (b), (d) and (e): the blank star is a class by itself. -/
theorem orthogonal_colourTreeTest_iff_noClass (hv : VariableSide Θ Ψ) :
    Orthogonal (placedSites Θ) (blank.disjointUnion (colourTree Θ W N c)) Ψ ↔
      (frame Ψ (colourTree Θ W N c)).NoClass selectStable := by
  have e := RawConstellation.disjointUnion_comm Ψ (colourTree Θ W N c)
  constructor
  · intro ho
    exact noClass_of_presentationEquiv e.symm ((blank_union_singleClass_iff _ _).mp ho.2)
  · intro hno
    have hno' : ((colourTree Θ W N c).disjointUnion Ψ).NoClass selectStable :=
      noClass_of_presentationEquiv e hno
    have hs := (blank_union_singleClass_iff (colourTree Θ W N c) Ψ).mpr hno'
    have ea := RawConstellation.disjointUnion_assoc blank (colourTree Θ W N c) Ψ
    obtain ⟨-, -, -, hone, -⟩ := frame_colourTree_facts (c := c) hΘ hW hN hv
    obtain ⟨M, hM⟩ := hv.support
    have hb : blank.SupportBelow 1 := fun j hj => by
      rw [blank_isSome hj]
      omega
    have hsTΨ := ProofStructure.supportBelow_disjointUnion
      (colourTree_supportBelow (c := c) hΘ hW hN) hM
    have hu : Universe (placedSites Θ)
        (blank.disjointUnion ((colourTree Θ W N c).disjointUnion Ψ)) := by
      refine ⟨⟨⟨_, hb.disjointUnion hsTΨ⟩, ?_, ?_⟩, ?_⟩
      · exact RawConstellation.AtMostOnePartner.disjointUnion (blank_noLinkAcross _)
          (RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha _ _ hd _ =>
            absurd (blank_rayRef ha ▸ hd.1) (not_selected_var 0))
          (RawConstellation.AtMostOnePartner.of_presentationEquiv e hone)
      · exact (RawConstellation.SingleClass.of_presentationEquiv ea hs).finiteClasses
      · intro k p y hy
        rw [RawConstellation.rayRef_disjointUnion] at hy
        split at hy
        · rw [blank_rayRef hy]
          exact .inr (PlainTerm.var 0)
        · rw [RawConstellation.rayRef_disjointUnion] at hy
          split at hy
          · exact colourTree_located hΘ hW _ _ _ hy
          · exact hv.located _ _ _ hy
    exact ⟨hu.of_equiv (fun _ h => h) ea.symm, hs⟩

include hΘ hW hN in
/-- **Orthogonality to a colour test.** For every sign-tested `Φ`, `Φ` passes `blank ⊎ T_{W,c}`
exactly when some class of `E Φ` is not `c`-constant. -/
theorem orthogonal_colourTreeTest_iff_split (h : SignTested Θ Φ) :
    Orthogonal (placedSites Θ) (blank.disjointUnion (colourTree Θ W N c)) Φ ↔
      SplitBy c (erasePlain Φ) := by
  have hv := (variableSide_of_signTested hΘ h).1
  rw [orthogonal_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ),
    orthogonal_colourTreeTest_iff_noClass hΘ hW hN hv]
  constructor
  · intro hno
    refine Classical.byContradiction fun hs => ?_
    obtain ⟨ℓ, hℓ⟩ := hv.exists_site hΘ
    obtain ⟨k, p, t, hk⟩ := hv.cover ℓ hℓ
    obtain ⟨d, -⟩ := frame_colourTree_singleClass hΘ hW hN hv
      ⟨k, RawConstellation.isSome_of_rayRef hk⟩ hs
    exact hno d
  · exact frame_colourTree_noClass hΘ hW hN hv

include hΘ hW hN in
/-- **The colour tests are in the universe**: they have no link. -/
theorem colourTreeTest_universe :
    Universe (placedSites Θ) (blank.disjointUnion (colourTree Θ W N c)) := by
  obtain ⟨hP, hd, -⟩ := dualWitFamily_basic hΘ hW
  have ray : ∀ {n q : Nat} {x : Term signature},
      (blank.disjointUnion (colourTree Θ W N c)).rayRef n q = some x →
        PlainTerm x ∨ ∃ ℓ, placedSites Θ ℓ ∧
          x = siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)) := fun {n q x} hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact .inl (blank_rayRef hx ▸ .var 0)
    · rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
      · exact .inl (PlainTerm.var 0)
      · exact .inr ⟨ℓ, hd ℓ hl, rfl⟩
  have hNs : (blank.disjointUnion (colourTree Θ W N c)).SupportBelow (2 * (1 + N)) :=
    ProofStructure.supportBelow_disjointUnion (fun j hj => by rw [blank_isSome hj]; omega)
      (colourTree_supportBelow (c := c) hΘ hW hN)
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hdl => ?_) hNs,
    fun k p x hx => ?_⟩
  · rcases ray hx with h | ⟨ℓ, -, rfl⟩
    · exact not_dual_plain_left h hdl
    · rcases ray hy with h | ⟨ℓ', -, rfl⟩
      · exact not_dual_plain_right h hdl
      · obtain ⟨e, rfl, -⟩ :=
          (dual_siteRay_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)).mp hdl
        cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e
  · rcases ray hx with h | ⟨ℓ, hℓ, rfl⟩
    · exact .inr h
    · exact .inl ⟨_, ℓ, _, hℓ, plainTerm_branchTerm _, rfl⟩

end Orthogonality

/-! ## Counting leaves -/

section Counting

/-- **An injection on a list without duplicates bounds its length.** -/
theorem length_le_of_injOn {α : Type} {L₁ L₂ : List α} (h₁ : L₁.Nodup) (f : α → α)
    (hmap : ∀ a ∈ L₁, f a ∈ L₂) (hinj : ∀ a ∈ L₁, ∀ a' ∈ L₁, f a = f a' → a = a') :
    L₁.length ≤ L₂.length := by
  have hnd : (L₁.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ha ha' hne e => hne (hinj _ ha _ ha' e))
      h₁)
  have hsub : L₁.map f ⊆ L₂ := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hmap a ha
  have := hnd.length_le_of_subset hsub
  rwa [List.length_map] at this

/-- **A list without duplicates whose members are all equal has at most one.** -/
theorem length_le_one_of_eq {α : Type} : ∀ {L : List α}, L.Nodup →
    (∀ a ∈ L, ∀ b ∈ L, a = b) → L.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | a :: b :: t, hL, h => by
      have hab : a = b := h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hab
      exact absurd hL (by simp)

/-- **Two distinct members make a list at least two long.** -/
theorem two_le_length {α : Type} {L : List α} {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    2 ≤ L.length := by
  have h := List.Nodup.length_le_of_subset (l₁ := [a, b]) (by simp [hab]) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb)
  simpa using h

end Counting

/-! ## M2.4: the linear members, cut out by colour tests -/

section Linear

variable {Θ : Placement} {c : StableSite → Branch} {Ψ Φ : RawConstellation signature}

/-- **The leaves of colour `b` on the atom `i` with the members' sign `s`.** -/
noncomputable def colourLeaves (Θ : Placement) (c : StableSite → Branch) (b : Branch) (i : Nat)
    (s : Bool) : List StableSite :=
  (leafList Θ).filter fun ℓ => c ℓ = b ∧ PlacedAtom Θ ℓ i ∧ placedSign Θ ℓ = s

theorem mem_colourLeaves {b : Branch} {i : Nat} {s : Bool} {ℓ : StableSite} :
    ℓ ∈ colourLeaves Θ c b i s ↔
      placedSites Θ ℓ ∧ c ℓ = b ∧ PlacedAtom Θ ℓ i ∧ placedSign Θ ℓ = s := by
  unfold colourLeaves
  rw [List.mem_filter, mem_leafList]
  simp

theorem colourLeaves_nodup (hΘ : PlacedApart Θ) {b : Branch} {i : Nat} {s : Bool} :
    (colourLeaves Θ c b i s).Nodup :=
  List.Nodup.sublist (List.filter_sublist) (leafList_nodup hΘ)

/-- **A charged colouring**: at some atom, some colour has not as many positive leaves as negative
ones. Defined from the placement and the colouring alone. -/
def Charged (Θ : Placement) (c : StableSite → Branch) : Prop :=
  ∃ b i, (colourLeaves Θ c b i true).length ≠ (colourLeaves Θ c b i false).length

/-- **The rays of a vehicle side at one leaf are one ray.** -/
theorem ray_unique (hv : VariableSide Θ Ψ) {k k' p p' : Nat} {b b' : Bool} {ℓ : StableSite}
    {t t' : Term signature} (h : Ψ.rayRef k p = some (siteRay b ℓ t))
    (h' : Ψ.rayRef k' p' = some (siteRay b' ℓ t')) : k = k' ∧ p = p' ∧ b = b' ∧ t = t' := by
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h
  obtain ⟨-, -, rfl⟩ := hv.side.rayRef_siteRay h'
  have e := hv.side.uniq h h'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [h] at h'
  obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj h')
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The other leaf of a leaf's class**, chosen. -/
noncomputable def mateLeaf (Ψ : RawConstellation signature) (ℓ : StableSite) : StableSite :=
  Classical.epsilon fun ℓ' => ∃ k p p' b z, Ψ.rayRef k p = some (siteRay b ℓ (.var z)) ∧
    Ψ.rayRef k p' = some (siteRay (!b) ℓ' (.var z))

theorem mateLeaf_spec (hl : LinClasses Ψ) {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hr : Ψ.rayRef k p = some (siteRay b ℓ (.var z))) :
    ∃ k₁ p₁ p₁' b₁ z₁, Ψ.rayRef k₁ p₁ = some (siteRay b₁ ℓ (.var z₁)) ∧
      Ψ.rayRef k₁ p₁' = some (siteRay (!b₁) (mateLeaf Ψ ℓ) (.var z₁)) := by
  obtain ⟨p', ℓ', hr', -⟩ := hl hr
  exact Classical.epsilon_spec (p := fun ℓ' => ∃ k p p' b z,
    Ψ.rayRef k p = some (siteRay b ℓ (.var z)) ∧ Ψ.rayRef k p' = some (siteRay (!b) ℓ' (.var z)))
    ⟨ℓ', k, p, p', b, z, hr, hr'⟩

/-- **In a linear member with no split class, every colour has charge zero at every atom**: the
mate of a leaf has the opposite sign, the same atom and the same colour, and the mate map is
injective on the leaves. -/
theorem not_charged_of_unsplit (hΘ : PlacedApart Θ) (hv : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ) (hl : LinClasses Ψ) (hs : ¬ SplitBy c Ψ) : ¬ Charged Θ c := by
  rintro ⟨b, i, hne⟩
  have held : ∀ ℓ, placedSites Θ ℓ → ∃ k p z,
      Ψ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ (.var z)) := fun ℓ hℓ => by
    obtain ⟨k, p, t, hk⟩ := hv.cover ℓ hℓ
    obtain ⟨z, rfl⟩ := hv.vars hk
    exact ⟨k, p, z, hk⟩
  have key : ∀ ℓ, placedSites Θ ℓ → placedSites Θ (mateLeaf Ψ ℓ) ∧
      placedSign Θ (mateLeaf Ψ ℓ) = !placedSign Θ ℓ ∧
      (∀ i, PlacedAtom Θ ℓ i → PlacedAtom Θ (mateLeaf Ψ ℓ) i) ∧ c (mateLeaf Ψ ℓ) = c ℓ := by
    intro ℓ hℓ
    obtain ⟨k, p, z, hk⟩ := held ℓ hℓ
    obtain ⟨k₁, p₁, p₁', b₁, z₁, h₁, h₁'⟩ := mateLeaf_spec hl hk
    obtain ⟨-, -, hb₁⟩ := hv.side.rayRef_siteRay h₁
    obtain ⟨-, hm, hbm⟩ := hv.side.rayRef_siteRay h₁'
    refine ⟨hm, by rw [← hbm, hb₁], fun i' hi' => ?_, ?_⟩
    · obtain ⟨⟨i'', ha, ha'⟩, -⟩ := hc h₁ h₁'
      rw [placedAtom_unique hΘ hi' ha]
      exact ha'
    · exact (Classical.byContradiction fun hne' =>
        hs ⟨k₁, p₁, p₁', b₁, !b₁, ℓ, _, z₁, h₁, h₁', fun e => hne' e.symm⟩)
  have inj : ∀ ℓ₁ ℓ₂, placedSites Θ ℓ₁ → placedSites Θ ℓ₂ → mateLeaf Ψ ℓ₁ = mateLeaf Ψ ℓ₂ →
      ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ hℓ₁ hℓ₂ e
    obtain ⟨k, p, z, hk⟩ := held ℓ₁ hℓ₁
    obtain ⟨k', p', z', hk'⟩ := held ℓ₂ hℓ₂
    obtain ⟨k₁, p₁, p₁', b₁, z₁, h₁, h₁'⟩ := mateLeaf_spec hl hk
    obtain ⟨k₂, p₂, p₂', b₂, z₂, h₂, h₂'⟩ := mateLeaf_spec hl hk'
    rw [← e] at h₂'
    obtain ⟨rfl, rfl, hbb, e'⟩ := ray_unique hv h₁' h₂'
    obtain rfl : z₁ = z₂ := by injection e'
    obtain rfl : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hbb ⊢
    obtain ⟨q, ℓq, -, huniq⟩ := hl h₁'
    have ne : ∀ {p₀ : Nat} {b₀ : Bool} {ℓ₀ : StableSite},
        Ψ.rayRef k₁ p₀ = some (siteRay b₀ ℓ₀ (.var z₁)) → b₀ ≠ !b₁ → p₀ = q := by
      intro p₀ b₀ ℓ₀ h₀ hb₀
      rcases huniq h₀ with rfl | rfl
      · rw [h₁'] at h₀
        exact absurd (siteRay_inj (Option.some.inj h₀)).1.symm hb₀
      · rfl
    have hb : ∀ b : Bool, b ≠ !b := fun b => by cases b <;> simp
    have e₁ := ne h₁ (hb b₁)
    have e₂ := ne h₂ (hb b₁)
    subst e₁ e₂
    rw [h₁] at h₂
    exact (siteRay_inj (Option.some.inj h₂)).2.1
  have le : ∀ s, (colourLeaves Θ c b i s).length ≤ (colourLeaves Θ c b i (!s)).length := by
    intro s
    refine length_le_of_injOn (colourLeaves_nodup hΘ) (mateLeaf Ψ) (fun a ha => ?_)
      (fun a ha a' ha' e => inj a a' (mem_colourLeaves.mp ha).1 (mem_colourLeaves.mp ha').1 e)
    obtain ⟨hℓ, hcol, hat, hsg⟩ := mem_colourLeaves.mp ha
    obtain ⟨hm, hms, hma, hmc⟩ := key a hℓ
    exact mem_colourLeaves.mpr ⟨hm, hmc.trans hcol, hma i hat, by rw [hms, hsg]⟩
  exact hne (Nat.le_antisymm (le true) (le false))

/-- **A class that is not a positive and a negative leaf**: from a ray whose class is not linear,
either its class has no positive ray, or no negative ray, or two negative rays (it has at most one
positive ray, by (c)). -/
theorem exists_bad_of_not_linClasses (hc : VariableClasses Θ Ψ) (hnl : ¬ LinClasses Ψ) :
    ∃ k p b ℓ z, Ψ.rayRef k p = some (siteRay b ℓ (.var z)) ∧
      ((∀ q ℓ', Ψ.rayRef k q ≠ some (siteRay true ℓ' (.var z))) ∨
        (∀ q ℓ', Ψ.rayRef k q ≠ some (siteRay false ℓ' (.var z))) ∨
        ∃ q q' ℓ₁ ℓ₂, q ≠ q' ∧ Ψ.rayRef k q = some (siteRay false ℓ₁ (.var z)) ∧
          Ψ.rayRef k q' = some (siteRay false ℓ₂ (.var z))) := by
  refine Classical.byContradiction fun hcon => hnl ?_
  intro k p b ℓ z hr
  have pos : ∃ q ℓ', Ψ.rayRef k q = some (siteRay true ℓ' (.var z)) :=
    Classical.byContradiction fun h => hcon ⟨k, p, b, ℓ, z, hr, .inl fun q ℓ' e => h ⟨q, ℓ', e⟩⟩
  have neg' : ∃ q ℓ', Ψ.rayRef k q = some (siteRay false ℓ' (.var z)) :=
    Classical.byContradiction fun h =>
      hcon ⟨k, p, b, ℓ, z, hr, .inr (.inl fun q ℓ' e => h ⟨q, ℓ', e⟩)⟩
  have one : ∀ {q q' : Nat} {ℓ₁ ℓ₂ : StableSite},
      Ψ.rayRef k q = some (siteRay false ℓ₁ (.var z)) →
        Ψ.rayRef k q' = some (siteRay false ℓ₂ (.var z)) → q = q' :=
    fun h h' => Classical.byContradiction fun hne =>
      hcon ⟨k, p, b, ℓ, z, hr, .inr (.inr ⟨_, _, _, _, hne, h, h'⟩)⟩
  obtain ⟨qp, ℓp, hpos⟩ := pos
  obtain ⟨qn, ℓn, hneg⟩ := neg'
  cases b with
  | true =>
      refine ⟨qn, ℓn, hneg, fun {q b' ℓ''} hq => ?_⟩
      cases b' with
      | true => exact .inl ((hc hq hr).2 rfl rfl)
      | false => exact .inr (one hq hneg)
  | false =>
      refine ⟨qp, ℓp, hpos, fun {q b' ℓ''} hq => ?_⟩
      cases b' with
      | true => exact .inr ((hc hq hpos).2 rfl rfl)
      | false => exact .inl (one hq hr)

/-- **The colouring of a class**: `l` on the leaves carrying `z` in the star `k`, `r` elsewhere. -/
noncomputable def classColouring (Ψ : RawConstellation signature) (k z : Nat) :
    StableSite → Branch :=
  fun ℓ => if ∃ q b, Ψ.rayRef k q = some (siteRay b ℓ (.var z)) then .left else .right

theorem classColouring_eq_left {k z : Nat} {ℓ : StableSite} :
    classColouring Ψ k z ℓ = .left ↔ ∃ q b, Ψ.rayRef k q = some (siteRay b ℓ (.var z)) := by
  unfold classColouring
  by_cases h : ∃ q b, Ψ.rayRef k q = some (siteRay b ℓ (.var z))
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun e => Branch.noConfusion e, fun h' => absurd h' h⟩

/-- **The colouring of a class splits no class**: a leaf carries `z` in the star `k` exactly when
its class is that one. -/
theorem not_split_classColouring (hv : VariableSide Θ Ψ) (k z : Nat) :
    ¬ SplitBy (classColouring Ψ k z) Ψ := by
  rintro ⟨k', p, p', b, b', ℓ, ℓ', z', h, h', hne⟩
  have key : ∀ {q : Nat} {b₀ : Bool} {ℓ₀ : StableSite},
      Ψ.rayRef k' q = some (siteRay b₀ ℓ₀ (.var z')) →
        (classColouring Ψ k z ℓ₀ = .left ↔ (k' = k ∧ z' = z)) := by
    intro q b₀ ℓ₀ h₀
    rw [classColouring_eq_left]
    constructor
    · rintro ⟨q₁, b₁, h₁⟩
      obtain ⟨e₁, -, -, e₂⟩ := ray_unique hv h₀ h₁
      exact ⟨e₁, Term.var.inj e₂⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨q, b₀, h₀⟩
  apply hne
  have two : ∀ x y : Branch, (x = .left ↔ y = .left) → x = y := fun x y hxy => by
    cases x <;> cases y <;> simp_all
  exact two _ _ ((key h).trans (key h').symm)

/-- A list with no member is empty. -/
theorem length_eq_zero_of_forall_not_mem {α : Type} {L : List α} (h : ∀ a, a ∉ L) :
    L.length = 0 := by
  cases L with
  | nil => rfl
  | cons a t => exact absurd List.mem_cons_self (h a)

/-- **The colouring of a non-linear class is charged**: its colour `l` is exactly the class, on one
atom, and has no positive leaf but some negative one, or the converse, or one positive leaf at most
and two negative ones. -/
theorem charged_classColouring (hΘ : PlacedApart Θ) (hv : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ) {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hr : Ψ.rayRef k p = some (siteRay b ℓ (.var z)))
    (hbad : (∀ q ℓ', Ψ.rayRef k q ≠ some (siteRay true ℓ' (.var z))) ∨
        (∀ q ℓ', Ψ.rayRef k q ≠ some (siteRay false ℓ' (.var z))) ∨
        ∃ q q' ℓ₁ ℓ₂, q ≠ q' ∧ Ψ.rayRef k q = some (siteRay false ℓ₁ (.var z)) ∧
          Ψ.rayRef k q' = some (siteRay false ℓ₂ (.var z))) :
    Charged Θ (classColouring Ψ k z) := by
  obtain ⟨⟨i, hi, -⟩, -⟩ := hc hr hr
  refine ⟨.left, i, ?_⟩
  have atom : ∀ {q : Nat} {b₀ : Bool} {ℓ₀ : StableSite},
      Ψ.rayRef k q = some (siteRay b₀ ℓ₀ (.var z)) → PlacedAtom Θ ℓ₀ i := by
    intro q b₀ ℓ₀ h₀
    obtain ⟨⟨i', h1, h2⟩, -⟩ := hc hr h₀
    rw [placedAtom_unique hΘ hi h1]
    exact h2
  have mem : ∀ {q : Nat} {b₀ : Bool} {ℓ₀ : StableSite},
      Ψ.rayRef k q = some (siteRay b₀ ℓ₀ (.var z)) →
        ℓ₀ ∈ colourLeaves Θ (classColouring Ψ k z) .left i b₀ := by
    intro q b₀ ℓ₀ h₀
    obtain ⟨-, hℓ₀, hb₀⟩ := hv.side.rayRef_siteRay h₀
    exact mem_colourLeaves.mpr ⟨hℓ₀, classColouring_eq_left.mpr ⟨q, b₀, h₀⟩, atom h₀, hb₀.symm⟩
  have back : ∀ {ℓ₀ : StableSite} {s : Bool},
      ℓ₀ ∈ colourLeaves Θ (classColouring Ψ k z) .left i s →
        ∃ q, Ψ.rayRef k q = some (siteRay s ℓ₀ (.var z)) := by
    intro ℓ₀ s h₀
    obtain ⟨-, hcol, -, hs⟩ := mem_colourLeaves.mp h₀
    obtain ⟨q, b₀, h₁⟩ := classColouring_eq_left.mp hcol
    obtain ⟨-, -, hb₀⟩ := hv.side.rayRef_siteRay h₁
    rw [hb₀, hs] at h₁
    exact ⟨q, h₁⟩
  rcases hbad with hno | hno | ⟨q, q', ℓ₁, ℓ₂, hqq, h₁, h₂⟩
  · cases b with
    | true => exact absurd hr (hno p ℓ)
    | false =>
        have e0 := length_eq_zero_of_forall_not_mem fun ℓ₀ h₀ => by
          obtain ⟨q, hq⟩ := back (s := true) h₀
          exact hno q ℓ₀ hq
        have := List.length_pos_of_mem (mem hr)
        omega
  · cases b with
    | false => exact absurd hr (hno p ℓ)
    | true =>
        have e0 := length_eq_zero_of_forall_not_mem fun ℓ₀ h₀ => by
          obtain ⟨q, hq⟩ := back (s := false) h₀
          exact hno q ℓ₀ hq
        have := List.length_pos_of_mem (mem hr)
        omega
  · have hℓ12 : ℓ₁ ≠ ℓ₂ := fun e => hqq (by subst e; exact (ray_unique hv h₁ h₂).2.1)
    have h2 := two_le_length (mem h₁) (mem h₂) hℓ12
    have h1 : (colourLeaves Θ (classColouring Ψ k z) .left i true).length ≤ 1 :=
      length_le_one_of_eq (colourLeaves_nodup hΘ) fun a ha a' ha' => by
        obtain ⟨qa, hqa⟩ := back ha
        obtain ⟨qa', hqa'⟩ := back ha'
        obtain rfl := (hc hqa hqa').2 rfl rfl
        rw [hqa] at hqa'
        exact (siteRay_inj (Option.some.inj hqa')).2.1
    omega

/-- **The colour tests of linearity**, `F_lin`: `blank ⊎ T_{W,c}` for every member `W` of the dual
witness family, every bound `N` of the keys of the leaves and every charged colouring `c`. They are
defined from the placement alone. -/
def linTests (Θ : Placement) : PreBehaviour signature :=
  fun T => ∃ W N c, DualWitFamily Θ W ∧ (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) ∧ Charged Θ c ∧
    T = blank.disjointUnion (colourTree Θ W N c)

/-- **Linear members pass the colour tests of linearity**: a linear member with no class split by
a charged colouring would make every colour's charge zero. -/
theorem linMember_orthogonal_linTests (hΘ : PlacedApart Θ) (h : LinMember Θ Φ)
    {T : RawConstellation signature} (hT : linTests Θ T) : Orthogonal (placedSites Θ) T Φ := by
  obtain ⟨W, N, c, hW, hN, hch, rfl⟩ := hT
  rw [orthogonal_colourTreeTest_iff_split hΘ hW hN h.1]
  have hne : Θ ≠ [] := by
    rintro rfl
    exact not_signTested_nil h.1
  obtain ⟨hv, -⟩ := variableSide_of_signTested hΘ h.1
  exact Classical.byContradiction fun hs =>
    not_charged_of_unsplit hΘ hv (variableClasses_erasePlain hΘ hne h.1) h.2 hs hch

/-- **A sign-tested member that is not linear fails a colour test of linearity**: the colouring
of one of its non-linear classes. -/
theorem exists_linTest_not_orthogonal (hΘ : PlacedApart Θ) (h : SignTested Θ Φ)
    (hnl : ¬ LinClasses (erasePlain Φ)) :
    ∃ T, linTests Θ T ∧ ¬ Orthogonal (placedSites Θ) T Φ := by
  have hne : Θ ≠ [] := by
    rintro rfl
    exact not_signTested_nil h
  obtain ⟨hv, -⟩ := variableSide_of_signTested hΘ h
  have hc : VariableClasses Θ (erasePlain Φ) := variableClasses_erasePlain hΘ hne h
  obtain ⟨k, p, b, ℓ, z, hr, hbad⟩ := exists_bad_of_not_linClasses hc hnl
  obtain ⟨W, hW⟩ := SitePartition.exists_dualWitFamily Θ
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  refine ⟨_, ⟨W, N, classColouring (erasePlain Φ) k z, hW, hN,
    charged_classColouring hΘ hv hc hr hbad, rfl⟩, fun ho => ?_⟩
  exact not_split_classColouring hv k z ((orthogonal_colourTreeTest_iff_split hΘ hW hN h).mp ho)

/-- **M2.4, the characterisation**: the linear members are the sign-tested members that pass the
colour tests of linearity. -/
theorem linMember_iff (hΘ : PlacedApart Θ) :
    LinMember Θ Φ ↔ SignTested Θ Φ ∧ ∀ T, linTests Θ T → Orthogonal (placedSites Θ) T Φ := by
  constructor
  · intro h
    exact ⟨h.1, fun T hT => linMember_orthogonal_linTests hΘ h hT⟩
  · rintro ⟨h, hT⟩
    refine ⟨h, @Classical.byContradiction _ fun hnl => ?_⟩
    obtain ⟨T, hT', hno⟩ := exists_linTest_not_orthogonal hΘ h hnl
    exact hno (hT T hT')

/-- **The tests of linearity, with the placement's tests and the sign test.** -/
def linAllTests (Θ : Placement) : PreBehaviour signature :=
  fun T => signTests Θ T ∨ linTests Θ T

/-- **M2.4, the linear members are the orthogonal of tests of the model**: of the placement's
tests, the sign test and the colour tests of linearity. -/
theorem linMember_eq_neg (hΘ : PlacedApart Θ) :
    LinMember Θ = neg (placedSites Θ) (linAllTests Θ) := by
  funext Φ
  apply propext
  rw [linMember_iff hΘ]
  constructor
  · rintro ⟨h, hT⟩
    have hs := (neg_signTests_iff (Θ := Θ) (Φ := Φ)).mpr h
    exact ⟨hs.1, fun T hT' => hT'.elim (hs.2 T) (hT T)⟩
  · intro h
    exact ⟨neg_signTests_iff.mp ⟨h.1, fun T hT => h.2 T (.inl hT)⟩, fun T hT => h.2 T (.inr hT)⟩

/-- **M2.4, biorthogonal closure**: `Lin(Θ)^⊥⊥ = Lin(Θ)`, in the universe of the leaves. -/
theorem linMember_biorthogonal (hΘ : PlacedApart Θ) :
    neg (placedSites Θ) (neg (placedSites Θ) (LinMember Θ)) = LinMember Θ := by
  rw [linMember_eq_neg hΘ]
  refine neg_neg_neg _ _ fun T hT => ?_
  rcases hT with hT | hT
  · rcases hT with hT | rfl
    · exact placedTests_universe hΘ hT
    · exact colourTest_universe (leafList_nodup hΘ) fun ℓ h => mem_leafList.mp h
  · obtain ⟨W, N, c, hW, hN, -, rfl⟩ := hT
    exact colourTreeTest_universe hΘ hW hN

end Linear

end TranscendentalSyntax.MLL.LocalisedStellar
