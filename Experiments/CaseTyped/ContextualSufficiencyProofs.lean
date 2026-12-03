import Experiments.CaseTyped.ContextualSufficiency
import Experiments.CaseTyped.BoundaryTestCensusProofs

/-!
# R_c⁺: positive B1.5, interfaces of case-defined arrows over the sequent's tests, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the statements of
`CaseTyped.ContextualSufficiency`, after the review of #557 (review 6177802951), item 5. No statement
of `CaseTyped.ContextualSufficiency`, or of any other module, is changed here, and every declaration
is in the namespace `ContextualSufficiency`. Work in progress: its status is in the docstrings of
the statements.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiency

open ConstantSplitCensus BoundaryTestCensus

/-! ## Terms and site rays -/

private theorem plainTerm_X : PlainTerm X := .var 0

/-- A site ray has the variables of its payload (a private helper). -/
private theorem hasVar_siteRay_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (LocalisedStellar.siteRay b ℓ t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, LocalisedStellar.arity_site ℓ⟩, h⟩⟩

/-- A closed term is unified with a pattern by matching it (a private helper). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-! ## The rays of a presentation and of its union with a test -/

section Rays

variable {l : Cases} {c : Term signature} {e : Bool}

/-- **The stars of a presentation** (support; ledger S0.sequent): the `k`-th case's. No choice. -/
theorem caseStars_apply (l : Cases) (k : Nat) :
    caseStars l k = l[k]?.map fun p => groundStar p.1 p.2 :=
  List.getElem?_map

/-- **The star at `k`, by its case** (support; ledger S0.sequent). No choice. -/
theorem caseStars_eq_some {k : Nat} {s : RawStar signature} :
    caseStars l k = some s ↔ ∃ q, l[k]? = some q ∧ s = groundStar q.1 q.2 := by
  rw [caseStars_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩, fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩⟩

/-- **A presentation has a star at each index of its list** (support; ledger S0.sequent). No
choice. -/
theorem occurs_caseStars {k : Nat} : Occurs (caseStars l) k ↔ k < l.length := by
  unfold Occurs
  rw [caseStars_apply, Option.isSome_map, Option.isSome_iff_ne_none, Ne, List.getElem?_eq_none_iff,
    Nat.not_le]

/-- **The rays of a presentation** (support; ledger S0.sequent): the `k`-th case's guard `+i(g)` at
`0` and output `−o(t)` at `1`, and no other ray. No choice. -/
theorem rayRef_caseStars {k p : Nat} {x : Term signature} :
    (caseStars l).rayRef k p = some x ↔ ∃ q, l[k]? = some q ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) q.2)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨q, hq, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar q.1 q.2).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (caseStars_eq_some.mpr ⟨q, hq, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (caseStars_eq_some.mpr ⟨q, hq, rfl⟩)]
      rfl

/-- **The rays of `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.sequent): the point's at `(0, 0)` and,
with `ε`, the consumer's at `(1, 0)`. No choice. -/
theorem rayRef_inputTest {j p : Nat} {x : Term signature}
    (h : (inputTest c e).rayRef j p = some x) :
    (j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ j = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  unfold inputTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rw [ite_eq_right hj, RawConstellation.rayRef_disjointUnion] at h
    by_cases hj' : j / 2 % 2 = 0
    · rw [ite_eq_left hj'] at h
      cases e with
      | false => simp [coPointAt, RawConstellation.rayRef, emptyConstellation] at h
      | true =>
          change (LocalisedStellar.oneRay true (rootSite 1) X).rayRef _ _ = some x at h
          obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
          exact .inr ⟨rfl, by omega, rfl, rfl⟩
    · rw [ite_eq_right hj'] at h
      simp [RawConstellation.rayRef, emptyConstellation] at h

/-- **The rays of a presentation's union with `[−i(c)] ⊎ (Q ⊎ ∅)`** (support; ledger S0.sequent):
the presentation's at even stars, the point's at `(1, 0)` and, with `ε`, the consumer's at
`(3, 0)`. No choice. -/
theorem rayRef_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    (k % 2 = 0 ∧ (caseStars l).rayRef (k / 2) p = some x) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, h⟩
  · rw [ite_eq_right hk] at h
    rcases rayRef_inputTest h with ⟨h0, hp, hx⟩ | ⟨he, h1, hp, hx⟩
    · exact .inr (.inl ⟨by omega, hp, hx⟩)
    · exact .inr (.inr ⟨he, by omega, hp, hx⟩)

/-- **The rays of the union, by kind** (support; ledger S0.sequent): a guard `+i(gₖ)` at `(2k, 0)`,
an output `−o(tₖ)` at `(2k, 1)`, the point `−i(c)` at `(1, 0)`, or, with `ε`, the consumer `+o(x)`
at `(3, 0)`. No choice. -/
theorem rayKind_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
      (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 1 ∧
        x = LocalisedStellar.siteRay false (rootSite 1) q.2) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (e = true ∧ k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) := by
  rcases rayRef_union h with ⟨hk, h⟩ | h | h
  · obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_caseStars.mp h
    · exact .inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **The union's rays at a star of the presentation** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_even (k p : Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).rayRef (2 * k) p = (caseStars l).rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  congr 1
  omega

/-- **The union's point** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_point :
    ((caseStars l).disjointUnion (inputTest c e)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false (rootSite 0) c) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold inputTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  rfl

/-- **The union's consumer, with `ε`** (support; ledger S0.sequent). No choice. -/
theorem rayRef_union_consumer :
    ((caseStars l).disjointUnion (inputTest c true)).rayRef 3 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) X) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold inputTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega), RawConstellation.rayRef_disjointUnion,
    ite_eq_left (by omega)]
  rfl

/-- **The stars of the union** (support; ledger S0.sequent): the presentation's at even indices
below twice its length, the point at `1` and, with `ε`, the consumer at `3`. No choice. -/
theorem occurs_union {k : Nat} (h : (((caseStars l).disjointUnion (inputTest c e)) k).isSome) :
    (k % 2 = 0 ∧ k / 2 < l.length) ∨ k = 1 ∨ (e = true ∧ k = 3) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, occurs_caseStars.mp h⟩
  · rw [ite_eq_right hk] at h
    unfold inputTest RawConstellation.disjointUnion at h
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_cons, List.length_nil] at this
      exact .inr (.inl (by omega))
    · rw [ite_eq_right hk'] at h
      by_cases hk'' : k / 2 / 2 % 2 = 0
      · rw [ite_eq_left hk''] at h
        cases e with
        | false => simp [coPointAt, emptyConstellation] at h
        | true =>
            have := RawConstellation.ofList_isSome_iff.mp h
            simp only [List.length_cons, List.length_nil] at this
            exact .inr (.inr ⟨rfl, by omega⟩)
      · rw [ite_eq_right hk''] at h
        simp [emptyConstellation] at h

/-- **Every ray of the union is a site ray, so coloured** (support; ledger S0.exec). No choice. -/
theorem hasColour_union {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (inputTest c e)).rayRef k p = some x) :
    x.hasColour = true := by
  rcases rayKind_union h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ <;> rfl

/-- **The union's support is below `2n + 4`** (support; ledger S0.sequent). No choice. -/
theorem supportBelow_union : ((caseStars l).disjointUnion (inputTest c e)).SupportBelow
    (2 * l.length + 4) := fun k hk => by
  rcases occurs_union hk with ⟨h1, h2⟩ | rfl | ⟨-, rfl⟩ <;> omega

end Rays

/-! ## Which rays are linked -/

section Links

variable {l : Cases} {c : Term signature} {e : Bool} {A : Bool → Nat → Prop}

/-- **In a presentation's union with `[−i(c)] ⊎ (Q ⊎ ∅)`, the links are the census links**
(support; ledger S0.duality), for a selection of both boundary sites' colours, plain cases and a
plain `c`: a guard with the point when it unifies with `c`, and, with `ε`, every output with the
consumer; nothing else, two rays of one sign, or at two sites, never being linked. No choice. -/
theorem linkedRefs_union_iff (hA : MatchesBoth A)
    (hl : ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2) (pc : PlainTerm c) (a b : Nat × Nat) :
    ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A a b ↔
      CensusLink l c e a b ∨ CensusLink l c e b a := by
  have plain1 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.1 := fun hq =>
    (hl _ (List.mem_of_getElem? hq)).1
  have plain2 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.2 := fun hq =>
    (hl _ (List.mem_of_getElem? hq)).2
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k₁, p₁⟩ := a
    obtain ⟨k₂, p₂⟩ := b
    rcases rayKind_union hx with ⟨j, q, hq, rfl, rfl, rfl⟩ | ⟨j, q, hq, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨he, rfl, rfl, rfl⟩ <;>
      rcases rayKind_union hy with ⟨j', q', hq', rfl, rfl, rfl⟩ | ⟨j', q', hq', rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨he', rfl, rfl, rfl⟩
    -- a guard
    · exact absurd hd (not_dual_sameSign (plain1 hq) (plain1 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plain2 hq') s01)
    · exact .inl (.inl ⟨j, ⟨q, hq, ((dual_siteRay_iff_at (plain1 hq) pc).mp hd).2.2.2.2⟩,
        rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) plainTerm_X s01)
    -- an output
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) (plain1 hq') s01.symm)
    · exact absurd hd (not_dual_sameSign (plain2 hq) (plain2 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) pc s01.symm)
    · exact .inl (.inr ⟨he', j, (List.getElem?_eq_some_iff.mp hq).1, rfl, rfl⟩)
    -- the point
    · exact .inr (.inl ⟨j', ⟨q', hq', ((dual_siteRay_iff_at (plain1 hq') pc).mp hd.symm
        ).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne pc (plain2 hq') s01)
    · exact absurd hd (not_dual_sameSign pc pc)
    · exact absurd hd (not_dual_of_site_ne pc plainTerm_X s01)
    -- the consumer
    · exact absurd hd (not_dual_of_site_ne plainTerm_X (plain1 hq') s01.symm)
    · exact .inr (.inr ⟨he, j', (List.getElem?_eq_some_iff.mp hq').1, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne plainTerm_X pc s01.symm)
    · exact absurd hd (not_dual_sameSign plainTerm_X plainTerm_X)
  · have guard : ∀ {j q}, l[j]? = some q → LocalisedStellar.Unifiable q.1 c →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A (2 * j, 0) (1, 0) :=
      fun hq hu => ⟨_, _, (rayRef_union_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inl ⟨rfl, rfl⟩⟩), rayRef_union_point,
        (dual_siteRay_iff_at (plain1 hq) pc).mpr ⟨hA.1.1, hA.1.2, rfl, rfl, hu⟩⟩
    have output : ∀ {j}, j < l.length → e = true →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A (2 * j, 1) (3, 0) := by
      rintro j hj rfl
      obtain ⟨q, hq⟩ : ∃ q, l[j]? = some q := ⟨l[j], List.getElem?_eq_getElem hj⟩
      exact ⟨_, _, (rayRef_union_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inr ⟨rfl, rfl⟩⟩), rayRef_union_consumer,
        (dual_siteRay_iff_at (plain2 hq) plainTerm_X).mpr
          ⟨hA.2.2, hA.2.1, rfl, rfl, (LocalisedStellar.unifiable_X _).symm⟩⟩
    have symm : ∀ {a b}, ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A a b →
        ((caseStars l).disjointUnion (inputTest c e)).LinkedRefs A b a :=
      fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
    unfold CensusLink
    rintro ((⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨he, j, hj, rfl, rfl⟩) |
      (⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨he, j, hj, rfl, rfl⟩))
    · exact guard hq hu
    · exact output hj he
    · exact symm (guard hq hu)
    · exact symm (output hj he)

end Links

/-! ## The fragment: its conditions -/

section Fragment

variable {A B : CaseSort genSignature.Base} {l : Cases}

/-- **The ray at position `p` of `[+i(g), −o(t)]`** (a private helper). -/
private theorem groundStar_ray (g t : Term signature) (p : Fin (groundStar g t).1) :
    ((groundStar g t).2 p = LocalisedStellar.siteRay true (rootSite 0) g ∧ p.val = 0) ∨
      ((groundStar g t).2 p = LocalisedStellar.siteRay false (rootSite 1) t ∧ p.val = 1) := by
  show ((if p.val = 0 then _ else _) = _ ∧ _) ∨ ((if p.val = 0 then _ else _) = _ ∧ _)
  have hp : p.val < 2 := p.isLt
  by_cases h : p.val = 0
  · rw [ite_eq_left h]
    exact .inl ⟨rfl, h⟩
  · rw [ite_eq_right h]
    exact .inr ⟨rfl, by omega⟩

/-- **A case-defined arrow presented by a list meets the conditions** (support; ledger S0.sequent):
it has a star (`exists_occurs_of_rcShaped`); each star is typed, so each guard is in `T_A` and each
output in `T_B` (`inT_of_rayTyped`); determinacy puts every variable of the output in the input
payload, the guard; two stars are alternatives of the split at the input, so their guards do not
unify (`SplitsWellShaped.disjoint`); and membership is exhaustiveness (`memberIffExhaustive_holds`),
an instance being a unifier. Choice: through `exists_occurs_of_rcShaped`. -/
theorem caseConditions_of_inFragment (hf : InFragment A B l) : CaseConditions A B l := by
  have hadm := hf.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hadm.toRcShaped
    intro hl
    rw [hl] at hk
    exact absurd (occurs_caseStars.mp hk) (by simp)
  · intro p hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨Γ, hΓ⟩ := hadm.typed k _ (caseStars_eq_some.mpr ⟨p, hk, rfl⟩)
    exact ⟨Γ, inT_of_rayTyped (arrowLocation_sortAt_input.trans rfl) (hΓ ⟨0, Nat.zero_lt_two⟩),
      inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) (hΓ ⟨1, Nat.one_lt_two⟩)⟩
  · intro p hp x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    have hs := caseStars_eq_some.mpr ⟨p, hk, rfl⟩
    obtain ⟨Γ, hΓ⟩ := hadm.typed k _ hs
    have ht := inT_of_rayTyped (arrowLocation_sortAt_output.trans rfl) (hΓ ⟨1, Nat.one_lt_two⟩)
    obtain ⟨τ, hτ, -⟩ := InTWith.exists_of_hasVar ht hx
    obtain ⟨q, ℓ, π, hℓ, hq, hπ⟩ := hadm.determinate k _ hs Γ hΓ x τ ⟨1, Nat.one_lt_two⟩ hτ
      (hasVar_siteRay_iff.mpr hx)
    rcases groundStar_ray p.1 p.2 q with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hq
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hq
      exact hπ
    · exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
  · intro k k' p p' hk hk' hne
    have ho : Occurs (caseStars l) k := occurs_caseStars.mpr (List.getElem?_eq_some_iff.mp hk).1
    have ho' : Occurs (caseStars l) k' :=
      occurs_caseStars.mpr (List.getElem?_eq_some_iff.mp hk').1
    exact hadm.splits.disjoint k k' (rootSite 0)
      (isAlternative_input (show arrowTyping A B 0 = some A from rfl) hadm.toRcShaped ho ho' hne.symm)
      (isAlternative_input (show arrowTyping A B 0 = some A from rfl) hadm.toRcShaped ho' ho hne)
      hne 0 0 p.1 p'.1 (rayRef_caseStars.mpr ⟨p, hk, .inl ⟨rfl, rfl⟩⟩)
      (rayRef_caseStars.mpr ⟨p', hk', .inl ⟨rfl, rfl⟩⟩)
  · intro a ha
    obtain ⟨k, s, Γ, q, π, hs, -, hq, θ, -, hθ⟩ :=
      (memberIffExhaustive_holds _ 0 1 A B rfl rfl _ hadm).mp hf.2 a ha
    obtain ⟨p, hk, rfl⟩ := caseStars_eq_some.mp hs
    refine ⟨p, List.mem_of_getElem? hk, (unifiable_iff_subst (ground_of_isValue ha)).mpr ⟨θ, ?_⟩⟩
    rcases groundStar_ray p.1 p.2 q with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hq
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hq
      exact hθ
    · exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)

/-- **A presentation has the arrow shape** (support; ledger S0.sequent): each star holds one `+` ray
at the input and one `−` ray at the output, and nothing else. No choice. -/
theorem arrowShape_caseStars : ArrowShape (rootSite 0) (rootSite 1) (caseStars l) where
  sign h := by
    obtain ⟨q, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨q, hq, -⟩ := caseStars_eq_some.mp hs
    exact ⟨0, q.1, rayRef_caseStars.mpr ⟨q, hq, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨q, hq, -⟩ := caseStars_eq_some.mp hs
    exact ⟨1, q.2, rayRef_caseStars.mpr ⟨q, hq, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨q, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_caseStars.mp h <;>
      obtain ⟨q', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_caseStars.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The rays of `[+i(g), −o(t)]` are typed** under a context that puts `g` in `T_A` and `t` in
`T_B` (a private helper). -/
private theorem rayTyped_case {Γ : SortCtx genSignature} {g t : Term signature}
    (hg : InT genSignature Γ A g) (ht : InT genSignature Γ B t) (j : Fin (groundStar g t).1) :
    RayTyped genSignature (arrowLocation (arrowTyping A B) 0 1) Γ ((groundStar g t).2 j) := by
  rcases groundStar_ray g t j with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
  · exact .inl ⟨true, rootSite 0, g, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans rfl, hg⟩⟩
  · exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans rfl, ht⟩⟩

/-- **A presentation that meets the conditions is a case-defined arrow** (support; ledger
S0.sequent): it is arrow-shaped, typed, finite, with a star and disjoint guards, so R_c-shaped
(`rcShaped_of_arrowShape`); determinate, every variable of a ray being one of the guard; and
exhaustive, a unifier of a typed guard with a closed value giving a typed instance
(`instanceSet_of_unifiable`), so a member (`memberIffExhaustive_holds`). No choice beyond the
lemmas'. -/
theorem inFragment_of_caseConditions (h : CaseConditions A B l) : InFragment A B l := by
  have hT : Typed genSignature (arrowLocation (arrowTyping A B) 0 1) (caseStars l) := by
    intro k s hs
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    obtain ⟨Γ, hg, ht⟩ := h.typed q (List.mem_of_getElem? hq)
    exact ⟨Γ, rayTyped_case hg ht⟩
  have hshape : RcShaped (arrowTyping A B) (arrowPlacement 0 1) (caseStars l) := by
    refine rcShaped_of_arrowShape (show arrowTyping A B 0 = some A from rfl) rfl
      arrowShape_caseStars hT ⟨l.length, fun k hk => occurs_caseStars.mp hk⟩
      ⟨0, occurs_caseStars.mpr (List.length_pos_iff.mpr h.nonempty)⟩ ?_
    intro k k' p p' π π' hne hk hk'
    obtain ⟨q, hq, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_caseStars.mp hk
    · obtain ⟨q', hq', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_caseStars.mp hk'
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
        exact h.disjoint k k' q q' hq hq' hne
      · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  have hdet : Determinate (arrowLocation (arrowTyping A B) 0 1) (arrowPlacement 0 1)
      (caseStars l) := by
    intro k s hs Γ _ x τ j _ hx
    obtain ⟨q, hq, rfl⟩ := caseStars_eq_some.mp hs
    refine ⟨⟨0, Nat.zero_lt_two⟩, rootSite 0, q.1, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    rcases groundStar_ray q.1 q.2 j with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hx
    · exact hasVar_siteRay_iff.mp hx
    · exact h.determinate q (List.mem_of_getElem? hq) x (hasVar_siteRay_iff.mp hx)
  have hadm : RcAdmissible (arrowTyping A B) (arrowPlacement 0 1) (caseStars l) :=
    { hshape with determinate := hdet }
  refine ⟨hadm, (memberIffExhaustive_holds _ 0 1 A B rfl rfl _ hadm).mpr fun a ha => ?_⟩
  obtain ⟨p, hp, hu⟩ := h.exhaustive a ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨Γ, hg, ht⟩ := h.typed p hp
  exact ⟨k, _, Γ, ⟨0, Nat.zero_lt_two⟩, p.1, caseStars_eq_some.mpr ⟨p, hk, rfl⟩, rayTyped_case hg ht,
    rfl, instanceSet_of_unifiable isValue_genValue hg ha hu.symm⟩

/-- **The fragment is the presentations that meet the conditions, proved** (generated; ledger
G0.exhaustive, given S0.*; the statement `fragmentCharacterised`): `caseConditions_of_inFragment`
and `inFragment_of_caseConditions`. -/
theorem fragmentCharacterised_holds : fragmentCharacterised :=
  fun _ _ _ => ⟨caseConditions_of_inFragment, inFragment_of_caseConditions⟩

/-- **Exactly one star matches each closed value** (support; ledger S0.exec): the guards are
exhaustive and pairwise non-unifiable, a closed value that two guards match unifying them. No
choice. -/
theorem existsUnique_matchesAt (h : CaseConditions A B l) {c : Term signature}
    (hc : IsValue genSignature A c) :
    ∃ k, MatchesAt l c k ∧ ∀ k', MatchesAt l c k' → k' = k := by
  obtain ⟨p, hp, hu⟩ := h.exhaustive c hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  refine ⟨k, ⟨p, hk, hu⟩, fun k' ⟨p', hk', hu'⟩ => Classical.byContradiction fun hne => ?_⟩
  obtain ⟨σ, hσ⟩ := (unifiable_iff_subst (ground_of_isValue hc)).mp hu
  obtain ⟨σ', hσ'⟩ := (unifiable_iff_subst (ground_of_isValue hc)).mp hu'
  exact h.disjoint k' k p' p hk' hk hne ⟨σ', σ, hσ'.trans hσ.symm⟩

end Fragment

/-! ## The tests and the pole -/

section Tests

/-- **Every test of the class is a test of the sequent, proved** (generated; ledger G0.roles, given
S0.*; the statement `testClassAdmissible`): by `arrowSequentTests`, the point `[−i(c)]` being a
closed point of `⟦A⟧`'s basis (`caseType_of_basisPoints`), `∅` a co-point of every type (#561's
`coPoints_empty`) and `ε` one too (`discardStar_coPoints`). No choice. -/
theorem testClassAdmissible_holds : testClassAdmissible := by
  rintro A B _ ⟨c, e, hc, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) c, coPointAt e, caseType_of_basisPoints ⟨c, hc, rfl⟩, ?_, rfl⟩
  cases e with
  | false => exact coPoints_empty B
  | true => exact discardStar_coPoints (sortInhabited_gen B)

/-- **The regime's pole separates nothing on the fragment over the class, proved** (generated;
ledger G0.roles, given S0.*; the statement `poleConstant`): an arrow of the fragment is a member of
`⊢ A^⊥, B`, so it passes every test of the sequent under `P_sh`, and every test of the class is one
(`testClassAdmissible_holds`). No choice beyond the lemmas'. -/
theorem poleConstant_holds : poleConstant :=
  fun A B _ hf X hX => hf.2.2 X (testClassAdmissible_holds A B X hX)

end Tests

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
