import Probe.IdentityAdmissible
import Probe.CutCoverage

/-!
# Probe (research only, #58 C3): identities at the literals

The criteria of `Probe/IdentityAdmissible.lean` at the two literals, as examples. Nothing here is a
classification of the objects.

**At a positive atom `Xⱼ`.** Every morphism into it is admissible at its output
(`admissibleAt_output_atom`): a member that misses the only leaf of a formula has an empty context
(track B's `empty_of_singleton`), and no member has a negative ray at a positive leaf (stage 2). So
the canonical identity is a left identity there (`canonicalIdentity_isLeftIdentity_atom`): the
notion of X2 is satisfiable. Dually, every morphism out of `Xⱼ^⊥` is admissible at its input, and
the canonical identity is a right identity there (`canonicalIdentity_isRightIdentity_negAtom`).

**At a negative atom `Xⱼ^⊥`.** The star `[+u(X), −v(j·r), +v(l)]` (`inertStar`), where `l` and `r`
are the two branch constants, is a member of `⊢ Xᵢ, Xⱼ^⊥`, with `Xᵢ` at `u` and `Xⱼ^⊥` at `v`, for
all `i` and `j` (`inertStar_mem`). As a morphism `Xᵢ^⊥ → Xⱼ^⊥` it has its designated ray at its
output (`leafCoverage_inertStar`) and also a ray of the tests' sign, so it is not admissible there
(`not_admissibleAt_inertStar`), and there is no left identity at `Xⱼ^⊥`
(`no_left_identity_negAtom`). The same star is a morphism `Xⱼ → Xᵢ`, so there is no right identity
at `Xⱼ` (`no_right_identity_atom`). What fails here is the condition on the signs; in
`no_left_identity_tensor` it is the coverage.

So a positive atom has a left identity and no right one, and a negative atom has a right identity
and no left one.

**Why the star is a member.** Without its last ray (`closedTwoRay`), it is by the gluing theorem of
`LocalisedStellar.Atoms`: each test is a side at each of its two rays, and its two payloads share no
variable, so the two links are solved separately (`closedTwoRay_mem`). The last ray is dual to
nothing (`inertStar_unlinked`): the tests have no negative ray at the leaf of `Xⱼ^⊥`
(`placedTests_no_negativeRay`), and `l` does not unify with `j·r`. Adding an unlinked ray keeps one
class on a tree (`orthogonal_addRay_of_tree`, `placed_test_tree`).

`hMGU` is used in the statements about identities only. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (litNeg etaWires)
open LocalisedStellar.FrozenCutRelocation (Moves)
open LocalisedStellar.Coverage (singleton_of_only empty_of_singleton)
open ProbeFormulaAssociativity (placed_no_negativeRay_at_atom placedTests_no_negativeRay)
open ProbeBlockDecomposition (placed_test_tree)
open SitePartition (wit_nonempty)

/-! ## A positive atom, with a context -/

section Positive

/-- **A member with a positive atom and a nonempty context is admissible at the atom**: it has its
designated ray, as a member that misses the only leaf of a formula has no context (track B's
`empty_of_singleton`), and no negative ray there (stage 2). -/
theorem admissibleAt_atom {j : Nat} {w : SequentVertex} {Θ : Placement}
    {Φ : RawConstellation signature} (hap : PlacedApart ((Formula.atom j, w) :: Θ)) (hne : Θ ≠ [])
    (h : placed ((Formula.atom j, w) :: Θ) Φ) : AdmissibleAt (.atom j) w Φ := by
  have hw : (w.1, w.2 ++ ([] : List Branch)) = w := by simp
  have hℓ : formulaSites (Formula.atom j) w (.address w) := rfl
  constructor
  · intro π hπ
    have hπ' : π = [] := List.mem_singleton.mp hπ
    subst hπ'
    refine ⟨hπ, ?_⟩
    rw [hw]
    obtain ⟨W, hW⟩ := wit_nonempty (Formula.dual (.atom j)) w
    have hs := singleton_of_only (ℓ := .address w) hW rfl fun ⟨x, hx, hn⟩ => hn hx
    refine Classical.byContradiction fun hm => hne ?_
    refine (empty_of_singleton hap h hW hs fun hp => hm ?_).2.1
    obtain ⟨k, hk, -⟩ := hp
    obtain ⟨p, t, ht⟩ := hk
    rw [placedSign_eq_leafSign hap List.mem_cons_self hℓ] at ht
    exact ⟨k, p, t, ht⟩
  · intro π hπ
    have hπ' : π = [] := List.mem_singleton.mp hπ
    subst hπ'
    rw [hw]
    rintro ⟨k, p, t, ht⟩
    exact placed_no_negativeRay_at_atom hap h (C := .atom j) List.mem_cons_self
      (i := j) ⟨rfl, rfl⟩ ht

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every morphism into `Xⱼ` is admissible at its output.** -/
theorem admissibleAt_output_atom {A : Formula} {j : Nat} {a b : SequentVertex}
    {f : RawConstellation signature} (hf : IsMorphism A (.atom j) a b f) :
    AdmissibleAt (.atom j) b f :=
  admissibleAt_atom (Θ := [(A.dual, a)])
    (placedApart_of_snd_perm hf.apart (List.Perm.swap b a []))
    (List.cons_ne_nil _ _) (placed_perm (List.Perm.swap _ _ _) hf.mem)

/-- **The canonical identity is a left identity at `Xⱼ`**, at any two apart addresses. -/
theorem canonicalIdentity_isLeftIdentity_atom (j : Nat) {b' c : SequentVertex}
    (hbc : MLL.Apart (Below b') (Below c)) :
    IsLeftIdentity hMGU (.atom j) b' c (etaWires (Formula.dual (.atom j)) b' c) :=
  (canonicalIdentity_isLeftIdentity_iff hMGU hbc).mpr fun hf => admissibleAt_output_atom hf

/-- **Every morphism out of `Xⱼ^⊥` is admissible at its input.** -/
theorem admissibleAt_input_negAtom {C : Formula} {j : Nat} {b' c : SequentVertex}
    {g : RawConstellation signature} (hg : IsMorphism (.negAtom j) C b' c g) :
    AdmissibleAt (Formula.dual (.negAtom j)) b' g :=
  admissibleAt_atom hg.apart (List.cons_ne_nil _ _) hg.mem

/-- **The canonical identity is a right identity at `Xⱼ^⊥`**, at any two apart addresses. -/
theorem canonicalIdentity_isRightIdentity_negAtom (j : Nat) {a b : SequentVertex}
    (hab : MLL.Apart (Below a) (Below b)) :
    IsRightIdentity hMGU (.negAtom j) a b (etaWires (Formula.dual (.negAtom j)) a b) :=
  (canonicalIdentity_isRightIdentity_iff hMGU hab).mpr fun hg => admissibleAt_input_negAtom hg

end Positive

/-! ## A negative atom: a star with an inert ray -/

section Negative

variable {u v : SequentVertex} {i j : Nat}

/-- The closed payload `j·r`. -/
abbrev closedPayload (j : Nat) : Term signature := dot (indexTerm j) (branchTerm .right)

theorem plainTerm_closedPayload (j : Nat) : PlainTerm (closedPayload j) :=
  plainTerm_dot_indexTerm j (plainTerm_branchTerm _)

theorem subst_closedPayload (θ : Nat → Term signature) (j : Nat) :
    Term.subst θ (closedPayload j) = closedPayload j := by
  rw [subst_dot, subst_indexTerm, subst_branchTerm]

/-- **It unifies with `j·X`.** -/
theorem unifiable_closedPayload_index (j : Nat) :
    Unifiable (closedPayload j) (dot (indexTerm j) X) := by
  refine ⟨Term.var, fun _ => branchTerm .right, ?_⟩
  rw [subst_closedPayload, subst_dot, subst_indexTerm]
  rfl

/-- **It does not unify with `l`.** -/
theorem not_unifiable_closedPayload_left (j : Nat) :
    ¬ Unifiable (closedPayload j) (branchTerm .left) := by
  rintro ⟨α, β, e⟩
  rw [subst_closedPayload, subst_branchTerm] at e
  injection e with h
  injection h with h'
  omega

/-- **The star `[+u(X), −v(j·r)]`.** -/
abbrev closedTwoRay (u v : SequentVertex) (j : Nat) : RawConstellation signature :=
  twoRay true (.address u) X false (.address v) (closedPayload j)

/-- **It is a member of `⊢ Xᵢ, Xⱼ^⊥`**, for all `i` and `j`: by the gluing theorem, each test is two
sides, one at each of its rays, and its two payloads have no common variable. -/
theorem closedTwoRay_mem (huv : u ≠ v) (i j : Nat) :
    placed [(.atom i, u), (.negAtom j, v)] (closedTwoRay u v j) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (closedTwoRay u v j).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  refine ⟨⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩, ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := false) hne plainTerm_X (plainTerm_closedPayload j)
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (j := j) _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (i := i) _ (.inr rfl),
        plainTerm_closedPayload j, rfl⟩
  · rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
    obtain ⟨t, ra, hA, -⟩ := test_side ha
    obtain ⟨s, rb, hB, hBne, hBu⟩ := member_side_neg_neg hb
    obtain ⟨α, β, e⟩ := hBu _ (plainTerm_closedPayload j) (unifiable_closedPayload_index j)
    rw [subst_closedPayload] at e
    have hg := gluing_universe_singleClass (c₁ := true) (c₂ := false) (w₁ := X)
      (w₂ := closedPayload j) (α := Term.var) (μ := fun _ => t) (β := β) hA hB hBne hne plainTerm_X
      (plainTerm_closedPayload j) ha.1.1.1.choose_spec hb.1.1.1.choose_spec
      ⟨by rw [Term.subst_var]; rfl, by rw [subst_closedPayload]; exact e⟩
    exact (show Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a
      ((closedTwoRay u v j).disjointUnion b) from hg).of_equiv
        (axiomEquiv a b (closedTwoRay u v j)).symm placedSites_of_sitesUnion

/-- **The star with an inert ray**, `[+u(X), −v(j·r), +v(l)]`. -/
def inertStar (u v : SequentVertex) (j : Nat) : RawConstellation signature :=
  addRay (closedTwoRay u v j) 0 (siteRay true (.address v) (branchTerm .left))

theorem inertStar_rayRef {k p : Nat} {x : Term signature}
    (h : (inertStar u v j).rayRef k p = some x) :
    x = siteRay true (.address u) X ∨ x = siteRay false (.address v) (closedPayload j) ∨
      x = siteRay true (.address v) (branchTerm .left) := by
  rcases rayRef_addRay h with h | ⟨-, -, -, rfl⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef h
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- **The inert ray is there.** -/
theorem hasSiteRay_inertStar : HasSiteRay (inertStar u v j) true (.address v) :=
  ⟨0, _, _, rayRef_addRay_starSize rfl⟩

/-- **The inert ray is dual to nothing**: not to the test's rays, as the tests have no negative ray
at the leaf of `Xⱼ^⊥`, nor to the star's own negative ray there, as `l` does not unify with
`j·r`. -/
theorem inertStar_unlinked (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)])
    {T : RawConstellation signature}
    (hT : placedTests [(Formula.atom i, u), (Formula.negAtom j, v)] T) :
    AddedRayUnlinked (closedTwoRay u v j) T 0 (siteRay true (.address v) (branchTerm .left)) := by
  have hsign : placedSign [(Formula.atom i, u), (Formula.negAtom j, v)] (.address v) = false := by
    rw [placedSign_eq_leafSign hΘ (c := (Formula.negAtom j, v))
      (List.mem_cons_of_mem _ List.mem_cons_self) rfl]
    simp [leafSign, isNegativeLeaf]
  have hp : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  intro b y hy hd
  rcases rayRef_frame_addRay hy with hy | ⟨-, -, -, rfl⟩
  · rw [RawConstellation.rayRef_disjointUnion] at hy
    split at hy
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
      · exact absurd ((dual_siteRay_iff hp plainTerm_X).mp hd).1 (by decide)
      · obtain ⟨-, -, α, β, e⟩ := (dual_siteRay_iff hp (plainTerm_closedPayload j)).mp hd
        exact not_unifiable_closedPayload_left j ⟨β, α, e.symm⟩
    · obtain ⟨c, ℓ, t, s, -, -, -, -, e₁, rfl, -⟩ := dual_located
        (L := placedSites [(Formula.atom i, u), (Formula.negAtom j, v)])
        (.inl ⟨_, _, _, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, hp, rfl⟩)
        (placedTests_located _ hT _ _ _ hy) hd
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj e₁
      exact placedTests_no_negativeRay _ hΘ hT hsign hy
  · exact not_dual_self _ _ hd

/-- **The star with the inert ray is a member of `⊢ Xᵢ, Xⱼ^⊥`.** -/
theorem inertStar_mem (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom j, v)]) :
    placed [(Formula.atom i, u), (Formula.negAtom j, v)] (inertStar u v j) := by
  have huv : u ≠ v := fun e => hΘ.head (Formula.negAtom j, v) List.mem_cons_self (.address u)
    ⟨[], by simp⟩ ⟨[], by simp [e]⟩
  have hM := closedTwoRay_mem huv i j
  have horth : ∀ T, placedTests [(Formula.atom i, u), (Formula.negAtom j, v)] T →
      Orthogonal (placedSites [(Formula.atom i, u), (Formula.negAtom j, v)])
        (inertStar u v j) T := fun T hT => by
    obtain ⟨hac, hreach⟩ := placed_test_tree hΘ (List.cons_ne_nil _ _) hM hT
    exact orthogonal_addRay_of_tree (hM.2 T hT).symm hac hreach (inertStar_unlinked hΘ hT)
      (.inl ⟨_, _, _, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
        plainTerm_branchTerm _, rfl⟩)
  have hN : (inertStar u v j).SupportBelow 1 := fun n hn => by
    have h : ((closedTwoRay u v j) n).isSome := (isSome_addRay n).symm.trans hn
    have := RawConstellation.ofList_isSome_iff.mp h
    simp at this
    omega
  refine ⟨⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hd => ?_) hN,
    fun k p x hx => ?_⟩, fun T hT => (horth T hT).symm⟩
  · have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
    have hl : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
    have hc := plainTerm_closedPayload j
    rcases inertStar_rayRef hx with rfl | rfl | rfl <;>
      rcases inertStar_rayRef hy with rfl | rfl | rfl <;>
      obtain ⟨h₁, h₂, α, β, e⟩ := (dual_siteRay_iff
        (by first | exact plainTerm_X | exact hc | exact hl)
        (by first | exact plainTerm_X | exact hc | exact hl)).mp hd <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ hne
      | exact absurd h₂.symm hne
      | exact not_unifiable_closedPayload_left j ⟨α, β, e⟩
      | exact not_unifiable_closedPayload_left j ⟨β, α, e.symm⟩
  · rcases inertStar_rayRef hx with rfl | rfl | rfl
    · exact .inl ⟨_, _, _, ⟨_, List.mem_cons_self, rfl⟩, plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
        plainTerm_closedPayload j, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
        plainTerm_branchTerm _, rfl⟩

/-- **The star as a morphism `Xᵢ^⊥ → Xⱼ^⊥`**, at the root addresses. -/
theorem inertStar_isMorphism (i j : Nat) :
    IsMorphism (.negAtom i) (.negAtom j) icA icB (inertStar icA icB j) :=
  have h : PlacedApart [(Formula.atom i, icA), (Formula.negAtom j, icB)] :=
    rootPlacement_apart [Formula.atom i, Formula.negAtom j] 0
  ⟨h, inertStar_mem h⟩

/-- **And as a morphism `Xⱼ → Xᵢ`.** -/
theorem inertStar_isMorphism_dual (i j : Nat) :
    IsMorphism (.atom j) (.atom i) icB icA (inertStar icA icB j) :=
  have h := inertStar_isMorphism i j
  ⟨placedApart_of_snd_perm h.apart (List.Perm.swap icB icA []),
    placed_perm (List.Perm.swap _ _ _) h.mem⟩

/-- **The star is not admissible at `Xⱼ^⊥`**: it has its inert ray there. -/
theorem not_admissibleAt_inertStar (j : Nat) :
    ¬ AdmissibleAt (.negAtom j) icB (inertStar icA icB j) := fun h =>
  h.rightSigns [] (List.mem_singleton.mpr rfl) hasSiteRay_inertStar

/-- **It has its designated ray there**: only the signs are wrong. -/
theorem leafCoverage_inertStar (j : Nat) :
    leafCoverage (.negAtom j) icB (inertStar icA icB j) [] :=
  ⟨List.mem_singleton.mpr rfl, 0, 1, _, rayRef_addRay_of_rayRef (R := closedTwoRay icA icB j) rfl⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **There is no left identity at `Xⱼ^⊥`.** -/
theorem no_left_identity_negAtom (j : Nat) :
    ¬ ∃ (b' c : SequentVertex) (u : RawConstellation signature),
      IsLeftIdentity hMGU (.negAtom j) b' c u :=
  fun ⟨_, _, _, hu⟩ => not_admissibleAt_inertStar j
    (hu.admissibleAt hMGU (inertStar_isMorphism 0 j))

/-- **There is no right identity at `Xⱼ`.** -/
theorem no_right_identity_atom (j : Nat) :
    ¬ ∃ (a b : SequentVertex) (u : RawConstellation signature),
      IsRightIdentity hMGU (.atom j) a b u :=
  fun ⟨_, _, _, hu⟩ => not_admissibleAt_inertStar j
    (hu.admissibleAt hMGU (inertStar_isMorphism_dual 0 j))

end Negative

end TranscendentalSyntax.MLL.ProbeFrozenCut
