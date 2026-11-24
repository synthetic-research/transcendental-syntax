import Experiments.LocalisedStellar.BalancedCompleteness
import Experiments.LocalisedStellar.BlockDecomposition
import Experiments.LocalisedStellar.Coverage
import Experiments.LocalisedStellar.UnitLaws

/-!
# The localised stellar model: which objects have identities

Which objects have an identity on one side, for the wired cut of all morphisms, in the localised
stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`). An object
has a left identity exactly when every morphism into it is admissible at its output, and then the
canonical identity is one; at the literals the answer is computed, and some objects have none. Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *Identities at an object* (`IsLeftIdentity`, `IsRightIdentity`). A left identity at `B`, at the
  addresses `b'` and `c`, is a morphism `u : B → B` such that, for every morphism `f : A → B` at
  addresses apart from its own, the composite `f` then `u` is `f` with its output relocated, up to
  the sites of plain rays; a right identity at `A` likewise for the morphisms out of `A`.
- *A left identity forces admissibility* (`IsLeftIdentity.admissibleAt`): if there is one at `B`,
  whatever it is, every morphism into `B` is admissible at its output, its signs as well as its
  coverage (`IsLeftIdentity.signProfile_eq`, from one equation, `signProfile_of_left_unit`, and a
  morphism put at fresh addresses, `exists_fresh_morphism`); dually on the right.
- *The criterion*, with the unit laws of `LocalisedStellar.UnitLaws`: the canonical identity is a
  left identity at `B` if and only if every morphism into `B` is admissible at its output, and
  there is a left identity at `B` if and only if the canonical identity is one, at any apart
  addresses; dually on the right.
  ```lean
  theorem canonicalIdentity_isLeftIdentity_iff
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {B : Formula} {b' c : SequentVertex} (hbc : Apart (Below b') (Below c)) :
      IsLeftIdentity hMGU B b' c (etaWires B.dual b' c) ↔
        ∀ {A : Formula} {a b : SequentVertex} {f : RawConstellation signature},
          IsMorphism A B a b f → AdmissibleAt B b f
  ```
  (`canonicalIdentity_isRightIdentity_iff`, `exists_isLeftIdentity_iff`,
  `exists_isRightIdentity_iff`).
- *At the literals.* Every morphism into `Xⱼ` is admissible at its output (`admissibleAt_atom`,
  `admissibleAt_output_atom`), so the canonical identity is a left identity at `Xⱼ`
  (`canonicalIdentity_isLeftIdentity_atom`), and dually a right identity at `Xⱼ^⊥`
  (`canonicalIdentity_isRightIdentity_negAtom`). The star `[+u(X), −v(j·r), +v(l)]` (`inertStar`)
  is a member of `⊢ Xᵢ, Xⱼ^⊥` (`inertStar_mem`); as a morphism `Xᵢ^⊥ → Xⱼ^⊥` it has its
  designated ray at its output (`leafCoverage_inertStar`) and also a ray of the tests' sign
  (`not_admissibleAt_inertStar`). So there is no left identity at `Xⱼ^⊥`
  (`no_left_identity_negAtom`) and, the same star read as a morphism `Xⱼ → Xᵢ`, no right identity
  at `Xⱼ` (`no_right_identity_atom`): full coverage is not enough, the signs fail.
- *A tensor with no left identity* (`no_left_identity_tensor`): the wire from the leaf `Xⱼ` of
  `Xⱼ ⊗ X_k^⊥` to `Xⱼ^⊥` is a morphism `Xⱼ → Xⱼ ⊗ X_k^⊥` (`placed_tensorWire`,
  `tensorWire_isMorphism`) that misses the leaf `X_k^⊥` (`not_admissibleAt_tensorWire`), so there is
  no left identity at `Xⱼ ⊗ X_k^⊥`, for any `j` and `k`; and, read as a morphism out of the dual
  (`tensorWire_isMorphism_dual`), no right identity at `Xⱼ^⊥ ⅋ X_k` (`no_right_identity_par`).
The equalities are `↔` of propositions; the laws inside the identities are up to the sites of plain
rays.

**What it does not say.** Which objects meet the criterion is decided only at the literals and at
`Xⱼ ⊗ X_k^⊥` and its dual; there is no classification of the objects. The quantifier in an identity
is over all morphisms; no restricted class is considered here. A positive atom has a left identity
and no right one, a negative atom the reverse. No category is claimed: where the canonical identity
is an identity for all morphisms, the composition of all morphisms is still a semicategory here, and
no category of them is stated.

**The proof** (#58 issuecomment-7132880741 and issuecomment-7134282713). One equation is enough: if
the composite of `f` with `u` is `f` relocated, then `f` has at its output the signs that `u` has,
since the composite has there the signs of `u` (`signProfile_output`) and the equality and the
relocation keep them. The canonical identity has the designated profile, so every morphism into an
object with a left identity has it. The converse is `leftInvariant_iff`. At a positive atom, a
member that misses the only leaf of a formula has no context (`placed_empty_of_singletonBlock`), and
no member has a negative ray at a positive leaf (`placed_no_negativeRay_at_atom`). The inert star:
without its last ray it is a member by the gluing theorem (`closedTwoRay_mem`); the last ray is dual
to nothing (`inertStar_unlinked`), and adding an unlinked ray keeps one class on a tree
(`orthogonal_addRay_of_tree`). The wire into the tensor: a test of `⊢ Xⱼ^⊥, Xⱼ ⊗ X_k^⊥` is a test of
`Xⱼ^⊥` and a member of `⊢ Xⱼ^⊥, X_k` (a par of members); the wire joins them in the tree of two cuts
(`two_cuts_oneClassTree`), closed at `X_k` by the test `∅`.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, in the composites.
- Item 2 [H4]: located rays and their links.
- Items 4–9 [H1–H4]: the membership of placements, the witness partitions and the tests.
- Item 10: the canonical identity and the axiom's vehicle.
Item 3 (the selection) is every stable site in the memberships, or the colours of the cut sites.

**Changes from the research proofs.** The probes' criterion of no identity is by coverage (two
morphisms with different coverages exclude identities, `no_left_identity` and its variants, not
ported); here it is by the signs, which the literals need anyway. The probes' morphism into
`Xⱼ ⊗ X_k^⊥` is the two-variable star `[+a(X), −y(Y)]`, which misses the leaf `Xⱼ`
(`Probe/IdentityMorphismFails.lean`, not ported); here it is a wire, which misses the leaf `X_k^⊥`
(`placed_tensorWire`, new, the mirror of `placed_missingWire`). The statements of
`no_left_identity_tensor` and `no_right_identity_par` are the probes', with the probes'
`tensorB j k` written out, and those on the inert star with its addresses `icA` and `icB` written
out as `(0, [])` and `(1, [])`. `apart_roots_zero_one` is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The unit laws themselves (`LocalisedStellar.UnitLaws`). Statements of the research
probes `Probe/NoIdentity.lean` (identities, and the two instances),
`Probe/AdmissibleFixedPoints.lean` (the criterion by the signs), `Probe/IdentityAdmissible.lean`
(the criterion) and `Probe/AtomIdentities.lean` (the literals), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (wit_nonempty)

/-! ## Identities at an object -/

section Identities

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A left identity at `B`**, at the addresses `b'` and `c`: a morphism `u : B → B` such that, for
every morphism `f : A → B` at addresses apart from its own, the composite `f` then `u` is `f`, with
its output relocated from `b` to `c` and its input kept, up to the sites of plain rays. -/
structure IsLeftIdentity (B : Formula) (b' c : SequentVertex)
    (u : RawConstellation signature) : Prop where
  morphism : IsMorphism B B b' c u
  law : ∀ {A : Formula} {a b : SequentVertex} {f : RawConstellation signature},
    PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)] → IsMorphism A B a b f →
      ∃ ρ : SiteRelocation, MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] ∧
        PlainSiteEquivalent (wiredCut hMGU B b b' f u) (ρ.relocate f)

/-- **A right identity at `A`**, at the addresses `a` and `b`: a morphism `u : A → A` such that, for
every morphism `g : A → C` at addresses apart from its own, the composite `u` then `g` is `g`, with
its input relocated from `b'` to `a` and its output kept, up to the sites of plain rays. -/
structure IsRightIdentity (A : Formula) (a b : SequentVertex)
    (u : RawConstellation signature) : Prop where
  morphism : IsMorphism A A a b u
  law : ∀ {C : Formula} {b' c : SequentVertex} {g : RawConstellation signature},
    PlacedApart [(A.dual, a), (A, b), (A.dual, b'), (C, c)] → IsMorphism A C b' c g →
      ∃ ρ : SiteRelocation, MovesPlacement ρ [(A.dual, b'), (C, c)] [(A.dual, a), (C, c)] ∧
        PlainSiteEquivalent (wiredCut hMGU A b b' u g) (ρ.relocate g)

variable {A B C : Formula} {a b b' c : SequentVertex} {f g u : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **One equation, for each sign**: if the composite of `f : A → B` with `u : B → B` is `f`,
relocated at its output, then `f` has at its output the signs that `u` has. -/
theorem signProfile_of_left_unit
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hu : IsMorphism B B b' c u) (hρ : ρ.MovesBelow b c)
    (h : PlainSiteEquivalent (wiredCut hMGU B b b' f u) (ρ.relocate f)) :
    signProfile B b f = signProfile B c u := by
  rw [← signProfile_output hMGU hap hf hu, signProfile_plainSite h,
    signProfile_relocate hf.mem.1.2 hρ]

/-- **One equation, for each sign**, at the input: if the composite of `u : A → A` with `g : A → C`
is `g`, relocated at its input, then `g` has at its input the signs that `u` has. -/
theorem signProfile_of_right_unit
    (hap : PlacedApart [(A.dual, a), (A, b), (A.dual, b'), (C, c)]) (hu : IsMorphism A A a b u)
    (hg : IsMorphism A C b' c g) (hρ : ρ.MovesBelow b' a)
    (h : PlainSiteEquivalent (wiredCut hMGU A b b' u g) (ρ.relocate g)) :
    signProfile A.dual b' g = signProfile A.dual a u := by
  rw [← signProfile_input hMGU hap hu hg, signProfile_plainSite h,
    signProfile_relocate hg.mem.1.2 hρ]

/-- **A morphism can be put at fresh addresses**, apart from two given apart ones. -/
theorem exists_fresh_morphism (D E : Formula) {v w : SequentVertex}
    (hvw : Apart (Below v) (Below w)) (hf : IsMorphism A B a b f) :
    ∃ (a₀ b₀ : SequentVertex) (σ : SiteRelocation), σ.MovesBelow a a₀ ∧ σ.MovesBelow b b₀ ∧
      IsMorphism A B a₀ b₀ (σ.relocate f) ∧
        PlacedApart [(A.dual, a₀), (B, b₀), (D, v), (E, w)] := by
  let N := max (v.1 + 1) (w.1 + 1)
  have ne : ∀ {u u' : SequentVertex}, u.1 ≠ u'.1 → Apart (Below u) (Below u') :=
    fun hne _ h₁ h₂ => hne ((index_of_below h₁).symm.trans (index_of_below h₂))
  have h₀ : Apart (Below ((N, []) : SequentVertex)) (Below (N + 1, [])) :=
    ne (show N ≠ N + 1 by omega)
  obtain ⟨σ, hσ, hσ', -⟩ := exists_movesBelow_two (Ξ := [])
    (hf.apart.head (B, b) List.mem_cons_self) h₀ (by simp) (by simp) (by simp) (by simp)
  have hm : MovesPlacement σ [(A.dual, a), (B, b)] [(A.dual, (N, [])), (B, (N + 1, []))] :=
    .cons _ hσ (.cons _ hσ' .nil)
  refine ⟨(N, []), (N + 1, []), σ, hσ, hσ',
    ⟨List.pairwise_pair.mpr h₀, hm.placed_iff.mpr hf.mem⟩, ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.pairwise_singleton _ _)))
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h₀
    · exact ne (show N ≠ v.1 by omega)
    · exact ne (show N ≠ w.1 by omega)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ne (show N + 1 ≠ v.1 by omega)
    · exact ne (show N + 1 ≠ w.1 by omega)
  · intro d hd
    rw [List.mem_singleton.mp hd]
    exact hvw

/-- **A left identity at `B` has the output signs of every morphism into `B`.** -/
theorem IsLeftIdentity.signProfile_eq (hu : IsLeftIdentity hMGU B b' c u)
    (hf : IsMorphism A B a b f) : signProfile B b f = signProfile B c u := by
  obtain ⟨a₀, b₀, σ, -, hσ, hσf, hap⟩ := exists_fresh_morphism B.dual B
    (hu.morphism.apart.head (B, c) List.mem_cons_self) hf
  obtain ⟨ρ, hρ, h⟩ := hu.law hap hσf
  rw [← signProfile_of_left_unit hMGU hap hσf hu.morphism hρ.tail.head h,
    signProfile_relocate hf.mem.1.2 hσ]

/-- **A right identity at `A` has the input signs of every morphism out of `A`.** -/
theorem IsRightIdentity.signProfile_eq (hu : IsRightIdentity hMGU A a b u)
    (hg : IsMorphism A C b' c g) : signProfile A.dual b' g = signProfile A.dual a u := by
  obtain ⟨b₀, c₀, σ, hσ, -, hσg, hap⟩ := exists_fresh_morphism A.dual A
    (hu.morphism.apart.head (A, b) List.mem_cons_self) hg
  have hap' : PlacedApart [(A.dual, a), (A, b), (A.dual, b₀), (C, c₀)] :=
    placedApart_of_addresses hap
  obtain ⟨ρ, hρ, h⟩ := hu.law hap' hσg
  rw [← signProfile_of_right_unit hMGU hap' hu.morphism hσg hρ.head h,
    signProfile_relocate hg.mem.1.2 hσ]

/-- **The roots `0` and `1` are apart.** -/
theorem apart_roots_zero_one : Apart (Below ((0, []) : SequentVertex)) (Below (1, [])) :=
  fun _ h₁ h₂ => absurd ((index_of_below h₁).symm.trans (index_of_below h₂)) (by decide)

/-- **If there is a left identity at `B`, every morphism into `B` is admissible at its output**:
with its signs, as well as its coverage. -/
theorem IsLeftIdentity.admissibleAt (hu : IsLeftIdentity hMGU B b' c u)
    (hf : IsMorphism A B a b f) : AdmissibleAt B b f := by
  have hid := canonicalIdentity_isAdmissible B apart_roots_zero_one
  rw [admissibleAt_iff_signProfile, hu.signProfile_eq hMGU hf,
    ← hu.signProfile_eq hMGU hid.morphism]
  exact admissibleAt_iff_signProfile.mp hid.output

/-- **If there is a right identity at `A`, every morphism out of `A` is admissible at its
input.** -/
theorem IsRightIdentity.admissibleAt (hu : IsRightIdentity hMGU A a b u)
    (hg : IsMorphism A C b' c g) : AdmissibleAt A.dual b' g := by
  have hid := canonicalIdentity_isAdmissible A apart_roots_zero_one
  rw [admissibleAt_iff_signProfile, hu.signProfile_eq hMGU hg,
    ← hu.signProfile_eq hMGU hid.morphism]
  exact admissibleAt_iff_signProfile.mp hid.input

end Identities

/-! ## The criterion -/

section Criterion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a b b' c : SequentVertex}

/-- **The canonical identity is a left identity at `B`** if and only if every morphism into `B` is
admissible at its output. -/
theorem canonicalIdentity_isLeftIdentity_iff (hbc : Apart (Below b') (Below c)) :
    IsLeftIdentity hMGU B b' c (etaWires B.dual b' c) ↔
      ∀ {A : Formula} {a b : SequentVertex} {f : RawConstellation signature},
        IsMorphism A B a b f → AdmissibleAt B b f :=
  ⟨fun hu _ _ _ _ hf => hu.admissibleAt hMGU hf,
    fun h => ⟨canonicalIdentity_isMorphism B hbc,
      fun hap hf => (leftInvariant_iff hMGU hap hf).mpr (h hf)⟩⟩

/-- **The canonical identity is a right identity at `A`** if and only if every morphism out of `A`
is admissible at its input. -/
theorem canonicalIdentity_isRightIdentity_iff (hab : Apart (Below a) (Below b)) :
    IsRightIdentity hMGU A a b (etaWires A.dual a b) ↔
      ∀ {C : Formula} {b' c : SequentVertex} {g : RawConstellation signature},
        IsMorphism A C b' c g → AdmissibleAt A.dual b' g :=
  ⟨fun hu _ _ _ _ hg => hu.admissibleAt hMGU hg,
    fun h => ⟨canonicalIdentity_isMorphism A hab,
      fun hap hg => (rightInvariant_iff hMGU hap hg).mpr (h hg)⟩⟩

/-- **There is a left identity at `B`**, at some addresses, if and only if the canonical identity is
one, at any apart addresses. -/
theorem exists_isLeftIdentity_iff :
    (∃ (b' c : SequentVertex) (u : RawConstellation signature), IsLeftIdentity hMGU B b' c u) ↔
      ∀ {b' c : SequentVertex}, Apart (Below b') (Below c) →
        IsLeftIdentity hMGU B b' c (etaWires B.dual b' c) :=
  ⟨fun ⟨_, _, _, hu⟩ _ _ hbc => (canonicalIdentity_isLeftIdentity_iff hMGU hbc).mpr
      fun hf => hu.admissibleAt hMGU hf,
    fun h => ⟨(0, []), (1, []), _, h apart_roots_zero_one⟩⟩

/-- **There is a right identity at `A`**, at some addresses, if and only if the canonical identity
is one, at any apart addresses. -/
theorem exists_isRightIdentity_iff :
    (∃ (a b : SequentVertex) (u : RawConstellation signature), IsRightIdentity hMGU A a b u) ↔
      ∀ {a b : SequentVertex}, Apart (Below a) (Below b) →
        IsRightIdentity hMGU A a b (etaWires A.dual a b) :=
  ⟨fun ⟨_, _, _, hu⟩ _ _ hab => (canonicalIdentity_isRightIdentity_iff hMGU hab).mpr
      fun hg => hu.admissibleAt hMGU hg,
    fun h => ⟨(0, []), (1, []), _, h apart_roots_zero_one⟩⟩

end Criterion

/-! ## A positive atom, with a context -/

section Positive

/-- **A member with a positive atom and a nonempty context is admissible at the atom**: it has its
designated ray, as a member that misses the only leaf of a formula has no context
(`placed_empty_of_singletonBlock`), and no negative ray there (`placed_no_negativeRay_at_atom`). -/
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
    have hs := singletonBlock_of_only (ℓ := .address w) hW rfl fun ⟨x, hx, hn⟩ => hn hx
    refine Classical.byContradiction fun hm => hne ?_
    refine (placed_empty_of_singletonBlock hap h hW hs fun hp => hm ?_).2.1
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
  admissibleAt_atom (Θ := [(A.dual, a)]) (placedApart_of_addresses hf.apart)
    (List.cons_ne_nil _ _) (placed_perm (List.Perm.swap _ _ _) hf.mem)

/-- **The canonical identity is a left identity at `Xⱼ`**, at any two apart addresses. -/
theorem canonicalIdentity_isLeftIdentity_atom (j : Nat) {b' c : SequentVertex}
    (hbc : Apart (Below b') (Below c)) :
    IsLeftIdentity hMGU (.atom j) b' c (etaWires (Formula.dual (.atom j)) b' c) :=
  (canonicalIdentity_isLeftIdentity_iff hMGU hbc).mpr fun hf => admissibleAt_output_atom hf

/-- **Every morphism out of `Xⱼ^⊥` is admissible at its input.** -/
theorem admissibleAt_input_negAtom {C : Formula} {j : Nat} {b' c : SequentVertex}
    {g : RawConstellation signature} (hg : IsMorphism (.negAtom j) C b' c g) :
    AdmissibleAt (Formula.dual (.negAtom j)) b' g :=
  admissibleAt_atom hg.apart (List.cons_ne_nil _ _) hg.mem

/-- **The canonical identity is a right identity at `Xⱼ^⊥`**, at any two apart addresses. -/
theorem canonicalIdentity_isRightIdentity_negAtom (j : Nat) {a b : SequentVertex}
    (hab : Apart (Below a) (Below b)) :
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

/-- **The inert ray is dual to nothing**: not to the tests' rays, as the tests have no negative ray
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

/-- **The star as a morphism `Xᵢ^⊥ → Xⱼ^⊥`**, at the roots `0` and `1`. -/
theorem inertStar_isMorphism (i j : Nat) :
    IsMorphism (.negAtom i) (.negAtom j) (0, []) (1, []) (inertStar (0, []) (1, []) j) :=
  have h : PlacedApart
      [(Formula.atom i, ((0, []) : SequentVertex)), (Formula.negAtom j, (1, []))] :=
    rootPlacement_apart [Formula.atom i, Formula.negAtom j] 0
  ⟨h, inertStar_mem h⟩

/-- **And as a morphism `Xⱼ → Xᵢ`.** -/
theorem inertStar_isMorphism_dual (i j : Nat) :
    IsMorphism (.atom j) (.atom i) (1, []) (0, []) (inertStar (0, []) (1, []) j) :=
  have h := inertStar_isMorphism i j
  ⟨placedApart_of_addresses h.apart, placed_perm (List.Perm.swap _ _ _) h.mem⟩

/-- **The star is not admissible at `Xⱼ^⊥`**: it has its inert ray there. -/
theorem not_admissibleAt_inertStar (j : Nat) :
    ¬ AdmissibleAt (.negAtom j) (1, []) (inertStar (0, []) (1, []) j) := fun h =>
  h.rightSigns [] (List.mem_singleton.mpr rfl) hasSiteRay_inertStar

/-- **It has its designated ray there**: only the signs are wrong. -/
theorem leafCoverage_inertStar (j : Nat) :
    leafCoverage (.negAtom j) (1, []) (inertStar (0, []) (1, []) j) [] :=
  ⟨List.mem_singleton.mpr rfl, 0, 1, _,
    rayRef_addRay_of_rayRef (R := closedTwoRay (0, []) (1, []) j) rfl⟩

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

/-! ## A tensor with no left identity, and its dual with no right one -/

section Tensor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {j k : Nat} {a b : SequentVertex}

include hMGU in
/-- **The wire from the leaf `Xⱼ` of `Xⱼ ⊗ X_k^⊥` at `b` to `Xⱼ^⊥` at `a` is a member of
`⊢ Xⱼ^⊥, Xⱼ ⊗ X_k^⊥`**: it misses the leaf `X_k^⊥`. A test of the sequent is a test `t₁` of `Xⱼ^⊥`
and one `t₂` of the tensor, a member of `⊢ Xⱼ^⊥, X_k` (a par of members); the wire, an axiom, joins
them in the tree of two cuts, closed at `X_k` by `∅`, a test of `X_k`. -/
theorem placed_tensorWire (j k : Nat) (hab : Apart (Below a) (Below b)) :
    placed [(.negAtom j, a), (.tensor (.atom j) (.negAtom k), b)] (wire (child b .left) a) := by
  have hl : Below b (.address (child b .left)) := below_of_child (below_self _)
  have hap : PlacedApart [(Formula.negAtom j, child b .left), (.negAtom j, a),
      (.atom k, child b .right)] := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro c hc ℓ h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hab ℓ h₂ (below_of_child h₁)
      · exact apart_children b ℓ h₁ h₂
    · intro c hc ℓ h₁ h₂
      simp only [List.mem_singleton] at hc
      subst hc
      exact hab ℓ h₁ (below_of_child h₂)
  have hw : placed [(.atom j, child b .left), (.negAtom j, a)] (wire (child b .left) a) :=
    wire_placed j fun e => hab _ (below_self a) (e ▸ hl)
  have hsub : ∀ ℓ, placedSites [(Formula.atom j, child b .left), (.negAtom j, a)] ℓ →
      placedSites [(.negAtom j, a), (.tensor (.atom j) (.negAtom k), b)] ℓ := by
    rintro ℓ ⟨c, hc, hℓ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .inl hℓ⟩
    · exact ⟨_, List.mem_cons_self, hℓ⟩
  refine ⟨⟨hw.1.1, hw.1.2.mono hsub⟩, ?_⟩
  rintro _ ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, rfl, rfl⟩, rfl⟩
  -- the test of the tensor is a member of `⊢ Xⱼ^⊥, X_k`, the test of `Xⱼ^⊥` one of `⊢ Xⱼ`
  have h₂ : placed [(Formula.negAtom j, child b .left), (.atom k, child b .right)] t₂ := by
    rw [← interp_dual] at ht₂
    refine par_subset_placed_append (Θ₁ := [(.negAtom j, child b .left)])
      (Θ₂ := [(.atom k, child b .right)]) (placedApart_of_addresses hap) ?_
    rw [placedSites_singleton, placedSites_singleton, placed_singleton, placed_singleton]
    exact ht₂
  have h₁ : placed [(Formula.atom j, a)] t₁ := by
    rw [placed_singleton, ← tests_dual]
    exact ht₁
  have h₀ : placedTests [(Formula.atom k, child b .right)]
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
    refine ⟨_, _, ?_, rfl, rfl⟩
    rw [← interp_dual, ← placed_singleton]
    exact empty_placed_negAtom k _
  have ht := two_cuts_oneClassTree hMGU (Γ := [(.atom k, child b .right)]) (Δ' := []) (Δ := [])
    hap h₂ hw h₁ h₀
  have e : ((((t₂.disjointUnion (wire (child b .left) a)).disjointUnion t₁).disjointUnion
      ((emptyConstellation signature).disjointUnion
        (emptyConstellation signature)))).PresentationEquiv
      ((t₁.disjointUnion (t₂.disjointUnion (emptyConstellation signature))).disjointUnion
        (wire (child b .left) a)) :=
    ((RawConstellation.PresentationEquiv.refl _).disjointUnion
      (RawConstellation.disjointUnion_empty_left _)).trans
      ((RawConstellation.disjointUnion_empty_right _).trans
        ((RawConstellation.disjointUnion_comm _ _).trans
          ((RawConstellation.disjointUnion_assoc _ _ _).symm.trans
            (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
              (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
              (RawConstellation.PresentationEquiv.refl _)))))
  have ht' := ht.of_presentationEquiv e
  have hT : placedTests [(.negAtom j, a), (.tensor (.atom j) (.negAtom k), b)]
      (t₁.disjointUnion (t₂.disjointUnion (emptyConstellation signature))) :=
    ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, rfl, rfl⟩, rfl⟩
  exact ⟨⟨⟨ht'.supportBelow, ht'.partner, ht'.single.finiteClasses⟩,
    Located.disjointUnion_same (placedTests_located _ hT) (hw.1.2.mono hsub)⟩, ht'.single⟩

/-- **The wire is not admissible at the tensor**: it has no ray at the leaf `X_k^⊥`. -/
theorem not_admissibleAt_tensorWire (j k : Nat) (hab : Apart (Below a) (Below b)) :
    ¬ AdmissibleAt (.tensor (.atom j) (.negAtom k)) b (wire (child b .left) a) := fun h => by
  obtain ⟨-, n, p, t, hn⟩ := h.complete [.right] (by simp [Formula.leafRoutes])
  rw [wire_eq_ofPairs] at hn
  obtain ⟨-, y, hy, e⟩ := rayRef_ofPairs_lt hn
  obtain ⟨-, hℓ, -⟩ := siteRay_inj (e : siteRay _ _ t = siteRay y.1 y.2 X)
  obtain ⟨e₁, he₁, hye⟩ := mem_pairEnds.mp (List.mem_of_getElem? hy)
  rw [List.mem_singleton.mp he₁] at hye
  rcases hye with rfl | rfl
  · exact absurd (route_eq_of_address hℓ) (by decide)
  · exact address_ne_of_apart hab [] [.right] (by rw [List.append_nil]; exact hℓ.symm)

include hMGU in
/-- **The wire as a morphism `Xⱼ → Xⱼ ⊗ X_k^⊥`.** -/
theorem tensorWire_isMorphism (j k : Nat)
    (hab : PlacedApart [(.negAtom j, a), (.tensor (.atom j) (.negAtom k), b)]) :
    IsMorphism (.atom j) (.tensor (.atom j) (.negAtom k)) a b (wire (child b .left) a) :=
  ⟨hab, placed_tensorWire hMGU j k (hab.head _ List.mem_cons_self)⟩

include hMGU in
/-- **And as a morphism `Xⱼ^⊥ ⅋ X_k → Xⱼ^⊥`.** -/
theorem tensorWire_isMorphism_dual (j k : Nat)
    (hab : PlacedApart [(.negAtom j, a), (.tensor (.atom j) (.negAtom k), b)]) :
    IsMorphism (Formula.tensor (.atom j) (.negAtom k)).dual (.negAtom j) b a
      (wire (child b .left) a) := by
  have h := tensorWire_isMorphism hMGU j k hab
  refine ⟨placedApart_of_addresses h.apart, ?_⟩
  rw [Formula.dual_dual]
  exact placed_perm (List.Perm.swap _ _ _) h.mem

/-- **There is no left identity at `Xⱼ ⊗ X_k^⊥`**: the wire is a morphism into it that misses the
leaf `X_k^⊥`, so it is not admissible at its output. -/
theorem no_left_identity_tensor (j k : Nat) :
    ¬ ∃ (b' c : SequentVertex) (u : RawConstellation signature),
      IsLeftIdentity hMGU (.tensor (.atom j) (.negAtom k)) b' c u :=
  fun ⟨_, _, _, hu⟩ => not_admissibleAt_tensorWire j k apart_roots_zero_one
    (hu.admissibleAt hMGU (tensorWire_isMorphism hMGU j k (List.pairwise_pair.mpr
      apart_roots_zero_one)))

/-- **There is no right identity at its dual, `Xⱼ^⊥ ⅋ X_k`**: the same wire is a morphism out of it
that misses the leaf `X_k^⊥` of its input. -/
theorem no_right_identity_par (j k : Nat) :
    ¬ ∃ (a b : SequentVertex) (u : RawConstellation signature),
      IsRightIdentity hMGU (Formula.tensor (.atom j) (.negAtom k)).dual a b u :=
  fun ⟨_, _, _, hu⟩ => by
    have h := hu.admissibleAt hMGU (tensorWire_isMorphism_dual hMGU j k
      (List.pairwise_pair.mpr apart_roots_zero_one))
    rw [Formula.dual_dual] at h
    exact not_admissibleAt_tensorWire j k apart_roots_zero_one h

end Tensor

end TranscendentalSyntax.MLL.LocalisedStellar
