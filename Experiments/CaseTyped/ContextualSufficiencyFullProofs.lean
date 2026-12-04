import Experiments.CaseTyped.ContextualSufficiencyFull
import Experiments.CaseTyped.ContextualSufficiencyKernels

/-!
# R_c⁺: positive B1.5 over the sequent's full test class, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves statements of
`CaseTyped.ContextualSufficiencyFull`, after the review of #557 (review 6177802951), item 5. No
statement of `CaseTyped.ContextualSufficiencyFull`, or of any other module, is changed here, and
every declaration is in the namespace `ContextualSufficiencyFull`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyFull

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels

/-! ## Terms -/

section Terms

private theorem plainTerm_X : PlainTerm X := .var 0

/-- A site ray has the variables of its payload (a private helper; #564's is private). -/
private theorem hasVar_siteRay_iff {b : Bool} {ℓ : StableSite} {t : Term signature} {x : Nat} :
    (LocalisedStellar.siteRay b ℓ t).HasVar x ↔ t.HasVar x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, LocalisedStellar.arity_site ℓ⟩, h⟩⟩

/-- A closed term is unified with a pattern by matching it (a private helper; #564's and #566's
are private). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-- **Two terms of one generated type that unify have a common closed sorted instance** (support;
ledger S0.pres): the sorted groundings of the two halves of a unifier
(`SortOracle.subst_sortedGrounding_of_inT`), which send both terms to the projection of their
common image, a closed value. At a sort with one closed value too. No choice. -/
theorem exists_commonInstance {Γ Δ : SortCtx genSignature} {τ : CaseSort genSignature.Base}
    {t h : Term signature} (ht : InT genSignature Γ τ t) (hh : InT genSignature Δ τ h)
    (hu : LocalisedStellar.Unifiable t h) :
    ∃ v, IsValue genSignature τ v ∧ InstanceSet genSignature Γ t v ∧
      InstanceSet genSignature Δ h v := by
  obtain ⟨α, β, e⟩ := hu
  have hθ := SortOracle.gen.closedSorted_sortedGrounding
    (fun _ s _ => sortInhabited_gen s) (Γ := Γ) α
  have hθ' := SortOracle.gen.closedSorted_sortedGrounding
    (fun _ s _ => sortInhabited_gen s) (Γ := Δ) β
  refine ⟨_, isValue_subst_of_closedSorted hθ ht, ⟨_, hθ, rfl⟩, ⟨_, hθ', ?_⟩⟩
  rw [SortOracle.gen.subst_sortedGrounding_of_inT hh,
    SortOracle.gen.subst_sortedGrounding_of_inT ht, e]

/-- **A common instance unifies** (support; ledger S0.pres). No choice. -/
theorem unifiable_of_commonInstance {Γ Δ : SortCtx genSignature} {t h v : Term signature}
    (ht : InstanceSet genSignature Γ t v) (hh : InstanceSet genSignature Δ h v) :
    LocalisedStellar.Unifiable t h := by
  obtain ⟨θ, -, rfl⟩ := ht
  obtain ⟨θ', -, e⟩ := hh
  exact ⟨θ, θ', e.symm⟩

end Terms

/-! ## The split tests and the pole -/

section Tests

/-- **The consumers of a well-sorted family are an interface test at `{o : B}`** (support; ledger
S0.universe): typed and finite (`universeOne_familyConsumers`), and their rays, all `+`, are linked
with none of them. No choice. -/
theorem testUniverse_familyConsumers {B : CaseSort genSignature.Base} {G : GuardFamily genSignature}
    (hws : WellSortedFamily genSignature B G) :
    TestUniverse (Location.single (rootSite 1) B) (familyConsumers (rootSite 1) G) := by
  refine ⟨universeOne_familyConsumers hws, fun k p j q x y hx hy => ?_⟩
  intro hd
  obtain ⟨-, hk, hx'⟩ := rayRef_familyConsumers hx
  obtain ⟨-, hj, hy'⟩ := rayRef_familyConsumers hy
  rw [hx', hy'] at hd
  obtain ⟨b, ℓ, u, u', h1, h2, -⟩ := hd
  have e1 := (LocalisedStellar.siteRay_inj h1).1
  have e2 := (LocalisedStellar.siteRay_inj h2).1
  cases b <;> simp at e1 e2

/-- **Every split test is a test of the sequent, proved** (generated; ledger G0.roles, given S0.*;
the statement `splitTestAdmissible`): by `arrowSequentTests`, the point `[−i(c)]` being a closed
point of `⟦A⟧`'s basis (`caseType_of_basisPoints`) and the consumers of an exhaustive disjoint
split a co-point of `B` (G2′'s (⇐), `coPoints_of_shape`). Choice: through `coPoints_of_shape`. -/
theorem splitTestAdmissible_holds : splitTestAdmissible := by
  rintro A B _ ⟨c, G, hc, ⟨hne, hws, hdisj, hexh⟩, rfl⟩
  refine (arrowSequentTests_holds genSignature (arrowTyping A B) 0 1 A B
    (fun _ => sortInhabited_gen _) rfl rfl _).mpr
    ⟨point (rootSite 0) c, familyConsumers (rootSite 1) G, caseType_of_basisPoints ⟨c, hc, rfl⟩,
      ?_, rfl⟩
  exact coPoints_of_shape (testUniverse_familyConsumers hws)
    (.inr ⟨G, hne, hws, hdisj, hexh, LocalisedStellar.ErasedEquivalent.refl _⟩)

/-- **The regime's pole separates nothing at the split tests, proved** (generated; ledger G0.roles,
given S0.*; the statement `splitPoleConstant`): an arrow of the fragment is a member of
`⊢ A^⊥, B`, so it passes every sequent test under `P_sh` (`splitTestAdmissible_holds`). Choice:
through `splitTestAdmissible_holds`. -/
theorem splitPoleConstant_holds : splitPoleConstant :=
  fun A B _ hf X hX => hf.2.2 X (splitTestAdmissible_holds A B X hX)

end Tests

/-! ## The rays and the links at a split test -/

section Rays

variable {l : Cases} {c : Term signature} {G : GuardFamily genSignature}

/-- **The rays of `[−i(c)] ⊎ (H ⊎ ∅)`** (support; ledger S0.sequent): the point's at `(0, 0)` and
the consumer `s`'s at `(4s + 1, 0)`. No choice. -/
theorem rayRef_splitTest {j p : Nat} {x : Term signature}
    (h : (splitTest c G).rayRef j p = some x) :
    (j = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (∃ s g, G[s]? = some g ∧ j = 4 * s + 1 ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  unfold splitTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · rw [ite_eq_right hj, RawConstellation.rayRef_disjointUnion] at h
    by_cases hj' : j / 2 % 2 = 0
    · rw [ite_eq_left hj'] at h
      obtain ⟨rfl, hs, rfl⟩ := rayRef_familyConsumers h
      exact .inr ⟨j / 2 / 2, _, List.getElem?_eq_getElem hs, by omega, rfl, rfl⟩
    · rw [ite_eq_right hj'] at h
      simp [RawConstellation.rayRef, emptyConstellation] at h

/-- **The rays of a presentation's union with a split test, by kind** (support; ledger S0.sequent):
a guard `+i(gₖ)` at `(2k, 0)`, an output `−o(tₖ)` at `(2k, 1)`, the point `−i(c)` at `(1, 0)`, or a
consumer `+o(hₛ)` at `(8s + 3, 0)`. No choice. -/
theorem rayKind_splitUnion {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest c G)).rayRef k p = some x) :
    (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 0) q.1) ∨
      (∃ j q, l[j]? = some q ∧ k = 2 * j ∧ p = 1 ∧
        x = LocalisedStellar.siteRay false (rootSite 1) q.2) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay false (rootSite 0) c) ∨
      (∃ s g, G[s]? = some g ∧ k = 8 * s + 3 ∧ p = 0 ∧
        x = LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := rayRef_caseStars.mp h
    · exact .inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨k / 2, q, hq, by omega, rfl, rfl⟩)
  · rw [ite_eq_right hk] at h
    rcases rayRef_splitTest h with ⟨h0, hp, hx⟩ | ⟨s, g, hg, h1, hp, hx⟩
    · exact .inr (.inr (.inl ⟨by omega, hp, hx⟩))
    · exact .inr (.inr (.inr ⟨s, g, hg, by omega, hp, hx⟩))

/-- **The union's rays at a star of the presentation** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_even (k p : Nat) :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef (2 * k) p = (caseStars l).rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  congr 1
  omega

/-- **The union's point** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_point :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false (rootSite 0) c) := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold splitTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  rfl

/-- **The union's consumer `s`** (support; ledger S0.sequent). No choice. -/
theorem rayRef_splitUnion_consumer {s : Nat} {g : SortCtx genSignature × Term signature}
    (hs : G[s]? = some g) :
    ((caseStars l).disjointUnion (splitTest c G)).rayRef (8 * s + 3) 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) g.2) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]
  unfold splitTest
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
    RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]
  have e : (8 * s + 3) / 2 / 2 / 2 = s := by omega
  rw [e]
  exact rayRef_familyConsumers_of_lt hlt

/-- **The stars of the union** (support; ledger S0.sequent): the presentation's at even indices
below twice its length, the point at `1` and the consumers at `8s + 3`. No choice. -/
theorem occurs_splitUnion {k : Nat}
    (h : (((caseStars l).disjointUnion (splitTest c G)) k).isSome) :
    (k % 2 = 0 ∧ k / 2 < l.length) ∨ k = 1 ∨ (∃ s, s < G.length ∧ k = 8 * s + 3) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    exact .inl ⟨hk, occurs_caseStars.mp h⟩
  · rw [ite_eq_right hk] at h
    unfold splitTest RawConstellation.disjointUnion at h
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_cons, List.length_nil] at this
      exact .inr (.inl (by omega))
    · rw [ite_eq_right hk'] at h
      by_cases hk'' : k / 2 / 2 % 2 = 0
      · rw [ite_eq_left hk''] at h
        have hs : k / 2 / 2 / 2 < G.length := occurs_familyConsumers.mp h
        exact .inr (.inr ⟨k / 2 / 2 / 2, hs, by omega⟩)
      · rw [ite_eq_right hk''] at h
        simp [emptyConstellation] at h

/-- **Every ray of the union is a site ray, so coloured** (support; ledger S0.exec). No choice. -/
theorem hasColour_splitUnion {k p : Nat} {x : Term signature}
    (h : ((caseStars l).disjointUnion (splitTest c G)).rayRef k p = some x) :
    x.hasColour = true := by
  rcases rayKind_splitUnion h with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ <;> rfl

/-- **At a split test, the links are the split links** (support; ledger S0.duality), for a selection
of both boundary sites' colours, plain cases, a plain `c` and plain guards: a guard with the point
when it unifies with `c`, and every output with every consumer whose guard it unifies with;
nothing else, two rays of one sign, or at two sites, never being linked. No choice. -/
theorem linkedRefs_splitUnion_iff {A : Bool → Nat → Prop} (hA : MatchesBoth A)
    (hl : ∀ q ∈ l, PlainTerm q.1 ∧ PlainTerm q.2) (pc : PlainTerm c)
    (hG : ∀ g ∈ G, PlainTerm g.2) (a b : Nat × Nat) :
    ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A a b ↔
      SplitLink l c G a b ∨ SplitLink l c G b a := by
  have plain1 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.1 := fun hq => (hl _ (List.mem_of_getElem? hq)).1
  have plain2 : ∀ {j : Nat} {q : Term signature × Term signature}, l[j]? = some q →
      PlainTerm q.2 := fun hq => (hl _ (List.mem_of_getElem? hq)).2
  have plainG : ∀ {s : Nat} {g : SortCtx genSignature × Term signature}, G[s]? = some g →
      PlainTerm g.2 := fun hg => hG _ (List.mem_of_getElem? hg)
  have s01 : rootSite 0 ≠ rootSite 1 := by decide
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain ⟨k₁, p₁⟩ := a
    obtain ⟨k₂, p₂⟩ := b
    rcases rayKind_splitUnion hx with ⟨j, q, hq, rfl, rfl, rfl⟩ | ⟨j, q, hq, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨s, g, hg, rfl, rfl, rfl⟩ <;>
      rcases rayKind_splitUnion hy with ⟨j', q', hq', rfl, rfl, rfl⟩ |
        ⟨j', q', hq', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨s', g', hg', rfl, rfl, rfl⟩
    -- a guard
    · exact absurd hd (not_dual_sameSign (plain1 hq) (plain1 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plain2 hq') s01)
    · exact .inl (.inl ⟨j, ⟨q, hq, ((dual_siteRay_iff_at (plain1 hq) pc).mp hd).2.2.2.2⟩,
        rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plain1 hq) (plainG hg') s01)
    -- an output
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) (plain1 hq') s01.symm)
    · exact absurd hd (not_dual_sameSign (plain2 hq) (plain2 hq'))
    · exact absurd hd (not_dual_of_site_ne (plain2 hq) pc s01.symm)
    · exact .inl (.inr ⟨j, s', ⟨q, g', hq, hg',
        ((dual_siteRay_iff_at (plain2 hq) (plainG hg')).mp hd).2.2.2.2⟩, rfl, rfl⟩)
    -- the point
    · exact .inr (.inl ⟨j', ⟨q', hq', ((dual_siteRay_iff_at (plain1 hq') pc).mp hd.symm
        ).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne pc (plain2 hq') s01)
    · exact absurd hd (not_dual_sameSign pc pc)
    · exact absurd hd (not_dual_of_site_ne pc (plainG hg') s01)
    -- a consumer
    · exact absurd hd (not_dual_of_site_ne (plainG hg) (plain1 hq') s01.symm)
    · exact .inr (.inr ⟨j', s, ⟨q', g, hq', hg,
        ((dual_siteRay_iff_at (plain2 hq') (plainG hg)).mp hd.symm).2.2.2.2⟩, rfl, rfl⟩)
    · exact absurd hd (not_dual_of_site_ne (plainG hg) pc s01.symm)
    · exact absurd hd (not_dual_sameSign (plainG hg) (plainG hg'))
  · have guard : ∀ {j q}, l[j]? = some q → LocalisedStellar.Unifiable q.1 c →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A (2 * j, 0) (1, 0) :=
      fun hq hu => ⟨_, _, (rayRef_splitUnion_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inl ⟨rfl, rfl⟩⟩), rayRef_splitUnion_point,
        (dual_siteRay_iff_at (plain1 hq) pc).mpr ⟨hA.1.1, hA.1.2, rfl, rfl, hu⟩⟩
    have output : ∀ {j s}, OutputMeets l G j s →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A (2 * j, 1) (8 * s + 3, 0) := by
      rintro j s ⟨q, g, hq, hg, hu⟩
      exact ⟨_, _, (rayRef_splitUnion_even _ _).trans
          (rayRef_caseStars.mpr ⟨_, hq, .inr ⟨rfl, rfl⟩⟩), rayRef_splitUnion_consumer hg,
        (dual_siteRay_iff_at (plain2 hq) (plainG hg)).mpr ⟨hA.2.2, hA.2.1, rfl, rfl, hu⟩⟩
    have symm : ∀ {a b}, ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A a b →
        ((caseStars l).disjointUnion (splitTest c G)).LinkedRefs A b a :=
      fun ⟨x, y, hx, hy, hd⟩ => ⟨y, x, hy, hx, hd.symm⟩
    unfold SplitLink
    rintro ((⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨j, s, hm, rfl, rfl⟩) |
      (⟨j, ⟨q, hq, hu⟩, rfl, rfl⟩ | ⟨j, s, hm, rfl, rfl⟩))
    · exact guard hq hu
    · exact output hm
    · exact symm (guard hq hu)
    · exact symm (output hm)

end Rays

/-! ## Scoped terms: one scope, and a principal unifier

A principal solution of a diagram's problem, its scopes merged into one vertex by the code
`ScopeCode.forFin`, is again principal (`mergedSolution`), so the actualisation sits at one vertex
and #564's `rayInjectiveExecution_of_actualisation` reads the entry. Its two halves at the two ends
of one link, reified, are a principal unifier of their payloads (`PrincipalUnifier`). -/

section Scoped

/-- The scoped form of a term forgets back to the term (a private helper). -/
private theorem forget_fromTerm {V : Type} (w : V) (t : Term signature) :
    ScopedTerm.forget (ScopedTerm.fromTerm w t) = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.fromTerm w (args i))) = _
      exact congrArg (Term.app head) (funext ih)

/-- Reifying a substituted term at one vertex (a private helper). -/
private theorem toSource_subst_fromTerm {n : Nat} (θ : Fin n → Nat → ScopedTerm signature (Fin n))
    (w : Fin n) (t : Term signature) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm w t)).toSource (ScopeCode.forFin n) =
      Term.subst (fun x => (θ w x).toSource (ScopeCode.forFin n)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm w (args i))).toSource _) = _
      exact congrArg (Term.app head) (funext ih)

/-- Forgetting a substituted scoped term, through its reification (a private helper). -/
private theorem forget_subst_toSource {n : Nat} (hn : 0 < n)
    (μ : Fin n → Nat → ScopedTerm signature (Fin n)) (s : ScopedTerm signature (Fin n)) :
    ScopedTerm.forget (ScopedTerm.subst μ s) =
      Term.subst (fun k => ScopedTerm.forget
        (μ (ScopeCode.forFinDecode n hn k).1 (ScopeCode.forFinDecode n hn k).2))
        (s.toSource (ScopeCode.forFin n)) := by
  induction s with
  | var w z =>
      show ScopedTerm.forget (μ w z) = ScopedTerm.forget
        (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w z)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w z)).2)
      rw [ScopeCode.forFinDecode_encode]
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.subst μ (args i))) =
        Term.app head (fun i => Term.subst _ ((args i).toSource _))
      exact congrArg (Term.app head) (funext ih)

/-- Merging every scope into the vertex `o` is reifying there (a private helper). -/
private theorem subst_merge {n : Nat} (o : Fin n) (s : ScopedTerm signature (Fin n)) :
    ScopedTerm.subst (fun w z => ScopedTerm.var o ((ScopeCode.forFin n).encode w z)) s =
      ScopedTerm.fromTerm o (s.toSource (ScopeCode.forFin n)) := by
  induction s with
  | var w z => rfl
  | app head args ih =>
      change ScopedTerm.app head _ = ScopedTerm.app head _
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **A principal solution with every value at one vertex** (a private helper): `u` followed by the
merging of every scope into `o`, which the decoding of `ScopeCode.forFin` undoes, so it is again
principal. -/
private def mergedSolution {Ψ : Constellation signature} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} (u : δ.PrincipalProblemSolution) (o : Fin δ.graph.vertexCount) :
    δ.PrincipalProblemSolution where
  substitution := fun w x =>
    ScopedTerm.fromTerm o ((u.substitution w x).toSource (ScopeCode.forFin _))
  solves := fun e => by
    have key : ∀ t, ScopedTerm.subst (fun w x =>
        ScopedTerm.fromTerm o ((u.substitution w x).toSource (ScopeCode.forFin _))) t =
        ScopedTerm.subst (fun w z => ScopedTerm.var o ((ScopeCode.forFin _).encode w z))
          (ScopedTerm.subst u.substitution t) := fun t => by
      rw [ScopedTerm.subst_comp]
      exact congrArg (ScopedTerm.subst · t) (funext fun w => funext fun x =>
        (subst_merge o _).symm)
    have h := u.solves e
    show ScopedTerm.subst _ (δ.underlyingEquation e).lhs =
      ScopedTerm.subst _ (δ.underlyingEquation e).rhs
    rw [key, key]
    exact congrArg _ h
  principal := fun η hη => by
    obtain ⟨μ, hμ⟩ := u.principal η hη
    have hn : 0 < δ.graph.vertexCount := Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt
    refine ⟨fun _ k => μ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2,
      fun w x => ?_⟩
    rw [hμ w x, ← subst_merge o, ScopedTerm.subst_comp]
    refine congrArg (ScopedTerm.subst · _) (funext fun w' => funext fun z => ?_)
    show μ w' z = μ (ScopeCode.forFinDecode _ hn ((ScopeCode.forFin _).encode w' z)).1
      (ScopeCode.forFinDecode _ hn ((ScopeCode.forFin _).encode w' z)).2
    rw [ScopeCode.forFinDecode_encode]

end Scoped

/-! ## Classes around one link: the leg

The leg of a link from the reference `(i, qL)` to the one-ray star `j`: its class, with every class
that has that link equal to it (#561's embedding argument), and its entry, the free ray
instantiated by a principal unifier of the two payloads. #564's leg lemmas ask the linked ray to
have one partner, which fails at a split test, where an output meets several consumers; here the
uniqueness is stated for the classes with the link, and the entry is read off a principal solution
for any payloads. The private helpers copy #564's, private there. -/

section Leg

variable {R : RawConstellation signature} {A : Bool → Nat → Prop}

/-- The graph with two vertices and one edge, from the first to the second. -/
private abbrev legGraph : FiniteMultigraph := ⟨2, 1, fun _ => 0, fun _ => 1⟩

private theorem legGraph_connected : legGraph.Connected := by
  refine ⟨by decide, fun u w => ?_⟩
  have h : ∀ x : Fin 2, FiniteMultigraph.Walk legGraph 0 x := fun x => match x with
    | ⟨0, _⟩ => .refl _
    | ⟨1, _⟩ => .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact (h u).symm.trans (h w)

private theorem legGraph_edge_eq (f g : Fin legGraph.edgeCount) : f = g :=
  Fin.ext (by
    have hf : f.val < 1 := f.isLt
    have hg : g.val < 1 := g.isLt
    omega)

/-- The leg's labels: the source and the target of its link. -/
private def legLabel (i j : Nat) : Fin 2 → Nat
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j

private theorem legLabel_getElem {i j : Nat} (k : Fin 2) :
    [i, j][k.val]? = some (legLabel i j k) :=
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The diagram of one link `e`, presented on `R` (a private helper). -/
private def legPresented (e : DependencyEdge R A) : PresentedDiagram R A where
  presentation :=
    { graph := legGraph
      map :=
        { vertex := legLabel e.source e.target
          vertexDefined := fun k => match k with
            | ⟨0, _⟩ => by
                show (R e.source).isSome = true
                rw [e.left.found]
                rfl
            | ⟨1, _⟩ => by
                show (R e.target).isSome = true
                rw [e.right.found]
                rfl
          edge := fun _ => e
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := legGraph_connected
  rayLinksSimple :=
    ⟨fun _ h => Nat.zero_ne_one (congrArg (fun p => p.vertex.val) h),
      fun f g hfg => absurd (legGraph_edge_eq f g) hfg⟩

/-- The leg's vertices in another diagram (a private helper). -/
private def legVertices {n : Nat} (u w : Fin n) : Fin 2 → Fin n
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => w

/-- The leg's embedding into a diagram with the same link (a private helper): its source to `u`,
its target to `w`, its edge to `a`. -/
private def legEmbedding {i j qL : Nat} (hij : i ≠ j) {e : DependencyEdge R A}
    (hs : e.source = i) (htg : e.target = j) (hl : e.left.index.val = qL)
    (hrr : e.right.index.val = 0) {ε : PresentedDiagram R A}
    (u w : Fin ε.presentation.graph.vertexCount) (a : Fin ε.presentation.graph.edgeCount)
    (hu : ε.presentation.map.vertex u = i) (hw : ε.presentation.map.vertex w = j)
    (ha : SameUndirectedLink (⟨u, qL⟩ : RayPort ε.presentation.graph) ⟨w, 0⟩
      (ε.presentation.leftPort a) (ε.presentation.rightPort a)) :
    DiagramEmbedding (presentedDiagramOver (legPresented e)) (presentedDiagramOver ε) :=
  have hvl : ∀ k : Fin 2, ε.presentation.map.vertex (legVertices u w k) = legLabel i j k :=
    fun k => match k with
      | ⟨0, _⟩ => hu
      | ⟨1, _⟩ => hw
  have hlab : ∀ k : Fin 2, (legPresented e).presentation.map.vertex k = legLabel i j k :=
    fun k => match k with
      | ⟨0, _⟩ => hs
      | ⟨1, _⟩ => htg
  { vertex :=
      { forward := legVertices u w
        injective := fun k k' h => by
          have e := (hvl k).symm.trans ((congrArg ε.presentation.map.vertex h).trans (hvl k'))
          match k, k', e with
          | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
          | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
          | ⟨0, _⟩, ⟨1, _⟩, e => exact absurd e hij
          | ⟨1, _⟩, ⟨0, _⟩, e => exact absurd e.symm hij }
    edge :=
      { forward := fun _ => a
        injective := fun f g _ => legGraph_edge_eq f g }
    starLabel := fun k => (hlab k).trans (hvl k).symm
    rayLink := fun _ => by
      show SameUndirectedLink (⟨u, e.left.index.val⟩ : RayPort ε.presentation.graph)
        ⟨w, e.right.index.val⟩ _ _
      rw [hl, hrr]
      exact ha }

/-- Correctness from one substitution per vertex (a private helper; #564's is private). -/
private theorem correct_of_vertexSubst {δ : PresentedDiagram R A}
    (θ : Fin (presentedDiagramOver δ).graph.vertexCount → Nat → Term signature)
    (h : ∀ e, Term.subst (θ ((presentedDiagramOver δ).graph.source e))
        (Term.underlying ((presentedDiagramOver δ).diagram.presentation.map.edge e).left.value) =
      Term.subst (θ ((presentedDiagramOver δ).graph.target e))
        (Term.underlying ((presentedDiagramOver δ).diagram.presentation.map.edge e).right.value)) :
    (presentedDiagramOver δ).correct2022 := by
  let δ' := presentedDiagramOver δ
  refine ⟨fun w x => ScopedTerm.fromTerm ⟨0, δ'.diagram.connected.1⟩ (θ w x), fun e => ?_⟩
  change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
    ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
  rw [ScopedTerm.subst_fromTerm_fromTerm θ, ScopedTerm.subst_fromTerm_fromTerm θ]
  exact congrArg _ (h e)

/-- A class's representative on `R` uses every linkable port (a private helper; #561's and #564's
are private). -/
private theorem onRaw_sealed (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A) :
    ∀ p, ¬ PortIncident (presentedDiagramOver d.onRaw) p →
      ¬ (presentedDiagramOver d.onRaw).Linkable p :=
  (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated

/-- The colour-erased site ray (a private helper; #564's is private). -/
private theorem underlying_siteRay (b : Bool) (ℓ : StableSite) {t : Term signature}
    (ht : PlainTerm t) :
    Term.underlying (LocalisedStellar.siteRay b ℓ t) = Term.app (.plain ℓ.colour) fun _ => t := by
  show Term.app (.plain ℓ.colour) (fun _ => Term.underlying t) = _
  rw [PlainTerm.underlying_eq ht]

/-- **The leg of a link, its entry from a principal unifier, and every class with that link**
(support; ledger S0.exec): for a link from the reference `(i, qL)`, a site ray `±ℓ(t)`, to the
one-ray star `j`, whose ray is `∓ℓ(h)`, with `t` and `h` plain and unifiable, and the star `i`'s
other ray `±ℓ'(g)`, at `qF`, linked to nothing, the diagram of the link is a correct saturated class
on `[i, j]` with one edge; every class with a vertex at `i` linked at `qL` to a vertex at `j` is
it, by #561's embedding argument (`sourceDiagram_eq_of_embedding`); and for every `hMGU` its entry
is `[±ℓ'(gσ)]` for a principal unifier `σ` of `t` and `h`, read off a principal solution of the
link, merged into one scope (`mergedSolution`, `rayInjectiveExecution_of_actualisation`). At a split
test, an unmatched star's leg to a consumer, whose entry is its guard ray instantiated; at a typed
point, a matched star's leg to the point, whose entry is its output instantiated. Choice: through
the class carrier, the embedding argument and the principal solution that `hMGU` gives. -/
theorem exists_legClassAt {i j qL qF : Nat} (hij : i ≠ j) (hq : qL ≠ qF)
    (hlink : R.LinkedRefs A (i, qL) (j, 0)) (hfree : ∀ b, ¬ R.LinkedRefs A (i, qF) b)
    (hrays : ∀ k p x, R.rayRef k p = some x → (k = i → p = qL ∨ p = qF) ∧ (k = j → p = 0))
    {bL bF : Bool} {ℓL ℓF : StableSite} {t h g : Term signature} (pt : PlainTerm t)
    (ph : PlainTerm h) (hx : R.rayRef i qL = some (LocalisedStellar.siteRay bL ℓL t))
    (hy : R.rayRef j 0 = some (LocalisedStellar.siteRay (!bL) ℓL h))
    (hz : R.rayRef i qF = some (LocalisedStellar.siteRay bF ℓF g))
    (hu : LocalisedStellar.Unifiable t h) :
    ∃ cl : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A, OnStars cl [i, j] 1 ∧
      (∀ hMGU : HMGU, ∃ σ ρ, PrincipalUnifier t h σ ρ ∧
        rayInjectiveExecution hMGU cl =
          Quotient.mk _ (unaryStar (LocalisedStellar.siteRay bF ℓF (Term.subst σ g)))) ∧
      ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) A)
        (u w : Fin d.onRaw.presentation.graph.vertexCount)
        (a : Fin d.onRaw.presentation.graph.edgeCount),
        d.onRaw.presentation.map.vertex u = i → d.onRaw.presentation.map.vertex w = j →
        SameUndirectedLink (⟨u, qL⟩ : RayPort d.onRaw.presentation.graph) ⟨w, 0⟩
          (d.onRaw.presentation.leftPort a) (d.onRaw.presentation.rightPort a) → d = cl := by
  obtain ⟨e, hs, htg, hl, hr⟩ := exists_edge_of_linkedRefs hlink
  let D := legPresented e
  let δ := presentedDiagramOver D
  have hi : DiagramRayInjective δ := fun _ f g _ _ => legGraph_edge_eq f g
  have hlab : ∀ k : Fin 2, D.presentation.map.vertex k = legLabel i j k := fun k => match k with
    | ⟨0, _⟩ => hs
    | ⟨1, _⟩ => htg
  have hports : ∀ p : RayPort legGraph, PortIncident δ p ↔ p = ⟨0, qL⟩ ∨ p = ⟨1, 0⟩ := by
    intro p
    have hl' : δ.diagram.presentation.leftPort (0 : Fin 1) = (⟨0, qL⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hl
    have hr' : δ.diagram.presentation.rightPort (0 : Fin 1) = (⟨1, 0⟩ : RayPort legGraph) :=
      congrArg (RayPort.mk _) hr
    constructor
    · rintro ⟨f, hf | hf⟩
      · rw [legGraph_edge_eq f 0, hl'] at hf
        exact .inl hf.symm
      · rw [legGraph_edge_eq f 0, hr'] at hf
        exact .inr hf.symm
    · rintro (rfl | rfl)
      · exact ⟨(0 : Fin 1), .inl hl'⟩
      · exact ⟨(0 : Fin 1), .inr hr'⟩
  have hpos : ∀ (k : Fin 2) (q : Nat) (x : Term signature),
      R.rayRef (legLabel i j k) q = some x →
        (legLabel i j k = i ∧ k.val = 0 ∧ (q = qL ∨ q = qF)) ∨ (k.val = 1 ∧ q = 0) :=
    fun k q x h => match k, h with
      | ⟨0, _⟩, h => .inl ⟨rfl, rfl, (hrays _ _ _ h).1 rfl⟩
      | ⟨1, _⟩, h => .inr ⟨rfl, (hrays _ _ _ h).2 rfl⟩
  have hray : ∀ (pv : Fin legGraph.vertexCount) (pp : Nat) (x : Term signature),
      δ.raw.rayRef (δ.diagram.presentation.map.vertex pv) pp = some x →
        R.rayRef (legLabel i j pv) pp = some x := fun pv pp x h => by
    have h' : R.rayRef (D.presentation.map.vertex pv) pp = some x := h
    rw [hlab pv] at h'
    exact h'
  have hseal : ∀ p, ¬ PortIncident δ p → ¬ δ.Linkable p := by
    rintro ⟨pv, pp⟩ hni hlk
    obtain ⟨b, x, y, hx, hy, hd⟩ := linkedRefs_of_linkable hlk
    have hx' := hray pv pp x hx
    rcases hpos pv pp x hx' with ⟨hli, hv0, hp | hp⟩ | ⟨hv1, hp⟩
    · refine hni ((hports _).mpr (.inl ?_))
      rw [hp]
      exact congrArg (fun k => (⟨k, qL⟩ : RayPort legGraph)) (Fin.ext hv0)
    · rw [hli, hp] at hx'
      exact hfree b ⟨x, y, hx', hy, hd⟩
    · refine hni ((hports _).mpr (.inr ?_))
      rw [hp]
      exact congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph)) (Fin.ext hv1)
  have hsat := rayInjectiveSaturated_of_not_linkable δ hi hseal
  obtain ⟨r0, hr0, hr0v⟩ := RawConstellation.exists_ray_of_rayRef hz
  have hfreeP : FreePort δ (⟨0, qF⟩ : RayPort legGraph) := by
    refine ⟨portAvailable_of_ray δ (⟨0, qF⟩ : RayPort legGraph) (r0.castOcc hs.symm) hr0,
      fun h => ?_⟩
    rcases (hports _).mp h with h | h
    · exact hq (congrArg RayPort.position h).symm
    · exact Nat.zero_ne_one (congrArg (fun p => p.vertex.val) h)
  have honly : ∀ p : RayPort legGraph, FreePort δ p → p = ⟨0, qF⟩ := by
    rintro ⟨pv, pp⟩ ⟨hav, hni⟩
    obtain ⟨r', hr'⟩ := δ.rawRayAtAvailablePort ⟨pv, pp⟩ hav
    have hx : R.rayRef (legLabel i j pv) pp = some r'.value := by
      have h := r'.rayRef_eq
      rw [show r'.index.val = pp from hr'] at h
      exact hray pv pp _ h
    rcases hpos pv pp _ hx with ⟨-, hv0, hp | hp⟩ | ⟨hv1, hp⟩
    · refine absurd ((hports _).mpr (.inl ?_)) hni
      rw [hp]
      exact congrArg (fun k => (⟨k, qL⟩ : RayPort legGraph)) (Fin.ext hv0)
    · rw [hp]
      exact congrArg (fun k => (⟨k, qF⟩ : RayPort legGraph)) (Fin.ext hv0)
    · refine absurd ((hports _).mpr (.inr ?_)) hni
      rw [hp]
      exact congrArg (fun k => (⟨k, 0⟩ : RayPort legGraph)) (Fin.ext hv1)
  let ord : IndexBijection (Fin 1) {p : RayPort δ.graph // FreePort δ p} :=
    { forward := fun _ => ⟨(⟨0, qF⟩ : RayPort legGraph), hfreeP⟩
      backward := fun _ => 0
      leftInv := fun k => Fin.ext (by
        have hk : k.val < 1 := k.isLt
        show 0 = k.val
        omega)
      rightInv := fun p => Subtype.ext (honly p.val p.property).symm }
  have hval : ∀ k, δ.freeRayValue (ord.forward k) = LocalisedStellar.siteRay bF ℓF g := fun _ =>
    (DiagramOver.freeRayValue_eq δ (ord.forward 0) (r0.castOcc hs.symm) hr0).trans hr0v
  have hel : e.left.value = LocalisedStellar.siteRay bL ℓL t :=
    LocalisedStellar.value_of_rayRef e.left (a := (i, qL)) (Prod.ext hs hl) hx
  have her : e.right.value = LocalisedStellar.siteRay (!bL) ℓL h :=
    LocalisedStellar.value_of_rayRef e.right (a := (j, 0)) (Prod.ext htg hr) hy
  obtain ⟨α, β, hαβ⟩ := hu
  have hc : δ.correct2022 := correct_of_vertexSubst
    (fun v => if v.val = 0 then α else β) fun _ => by
      show Term.subst α (Term.underlying e.left.value) =
        Term.subst β (Term.underlying e.right.value)
      rw [hel, her, underlying_siteRay _ _ pt, underlying_siteRay _ _ ph]
      show Term.app _ (fun _ => Term.subst α t) = Term.app _ (fun _ => Term.subst β h)
      rw [hαβ]
  refine ⟨⟨⟨sourceDiagramOf δ, hi⟩, hsat, hc⟩, ⟨δ, rfl, rfl, rfl, fun k => ?_⟩, fun hMGU => ?_,
    fun d u w a hu hw ha => ?_⟩
  · show [i, j][k.val]? = some (D.presentation.map.vertex k)
    rw [hlab k]
    exact legLabel_getElem k
  · let v₀ : Fin δ.graph.vertexCount := ⟨0, Nat.zero_lt_two⟩
    let v₁ : Fin δ.graph.vertexCount := ⟨1, Nat.one_lt_two⟩
    let e₀ : Fin δ.graph.edgeCount := ⟨0, Nat.one_pos⟩
    obtain ⟨u₀⟩ := δ.principalProblemSolution_exists_of_singleMGU hc (hMGU _)
    have heq : ∀ η : Fin δ.graph.vertexCount → Nat → ScopedTerm signature (Fin δ.graph.vertexCount),
        ScopedEquation.Satisfied η (δ.underlyingEquation e₀) ↔
          ScopedTerm.subst η (ScopedTerm.fromTerm v₀
              (Term.underlying (LocalisedStellar.siteRay bL ℓL t))) =
            ScopedTerm.subst η (ScopedTerm.fromTerm v₁
              (Term.underlying (LocalisedStellar.siteRay (!bL) ℓL h))) := by
      intro η
      show ScopedTerm.subst η (ScopedTerm.fromTerm v₀ (Term.underlying e.left.value)) =
          ScopedTerm.subst η (ScopedTerm.fromTerm v₁ (Term.underlying e.right.value)) ↔ _
      rw [hel, her]
    refine ⟨fun x => (u₀.substitution v₀ x).toSource (ScopeCode.forFin _),
      fun y => (u₀.substitution v₁ y).toSource (ScopeCode.forFin _), ⟨?_, fun σ' ρ' h' => ?_⟩, ?_⟩
    · have h0 := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) ((heq _).mp (u₀.solves e₀))
      rw [toSource_subst_fromTerm, toSource_subst_fromTerm, underlying_siteRay _ _ pt,
        underlying_siteRay _ _ ph] at h0
      injection h0 with _ h1
      exact congrFun h1 ⟨0, LocalisedStellar.arity_site ℓL⟩
    · let θ : Fin δ.graph.vertexCount → Nat → Term signature := fun v =>
        if v.val = 0 then σ' else ρ'
      have hsol : ∀ f, ScopedEquation.Satisfied (fun v x => ScopedTerm.fromTerm v₀ (θ v x))
          (δ.underlyingEquation f) := fun f => by
        rw [legGraph_edge_eq f e₀, heq, ScopedTerm.subst_fromTerm_fromTerm,
          ScopedTerm.subst_fromTerm_fromTerm, underlying_siteRay _ _ pt, underlying_siteRay _ _ ph]
        show ScopedTerm.fromTerm v₀ (Term.app _ (fun _ => Term.subst σ' t)) =
          ScopedTerm.fromTerm v₀ (Term.app _ (fun _ => Term.subst ρ' h))
        rw [h']
      obtain ⟨μ, hμ⟩ := u₀.principal _ hsol
      have hn : 0 < δ.graph.vertexCount := Nat.zero_lt_two
      refine ⟨fun k => ScopedTerm.forget
        (μ (ScopeCode.forFinDecode _ hn k).1 (ScopeCode.forFinDecode _ hn k).2), fun x => ?_,
        fun y => ?_⟩
      · have h1 : ScopedTerm.forget (ScopedTerm.fromTerm v₀ (θ v₀ x)) =
            ScopedTerm.forget (ScopedTerm.subst μ (u₀.substitution v₀ x)) :=
          congrArg ScopedTerm.forget (hμ v₀ x)
        rw [forget_fromTerm, forget_subst_toSource hn] at h1
        exact h1
      · have h1 : ScopedTerm.forget (ScopedTerm.fromTerm v₀ (θ v₁ y)) =
            ScopedTerm.forget (ScopedTerm.subst μ (u₀.substitution v₁ y)) :=
          congrArg ScopedTerm.forget (hμ v₁ y)
        rw [forget_fromTerm, forget_subst_toSource hn] at h1
        exact h1
    · refine rayInjectiveExecution_of_actualisation hMGU δ rfl (mergedSolution u₀ v₀) v₀
        (fun _ => LocalisedStellar.siteRay bF ℓF
          (Term.subst (fun x => (u₀.substitution v₀ x).toSource (ScopeCode.forFin _)) g))
        ord fun k => ?_
      show ScopedTerm.subst (mergedSolution u₀ v₀).substitution (δ.freeRayTerm (ord.forward k)) = _
      rw [DiagramOver.freeRayTerm_eq_freeRayValue, hval k]
      exact ScopedTerm.subst_fromTerm_fromTerm
        (fun w x => (u₀.substitution w x).toSource (ScopeCode.forFin _)) v₀ v₀ _
  · have h := sourceDiagram_eq_of_embedding (legEmbedding hij hs htg hl hr u w a hu hw ha)
      d.onRaw_rayInjective hseal
    exact (Subtype.ext (Subtype.ext (h.trans d.onRaw_class))).symm

end Leg

end ContextualSufficiencyFull

end TranscendentalSyntax.MLL.CaseTyped
