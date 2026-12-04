import Experiments.CaseTyped.ContextualSufficiencyMixedProofs

/-!
# R_c⁺: positive B1.5 at the typed points against splits, the mixed class, calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two fixtures of item 4 of
`CaseTyped.ContextualSufficiencyMixed`, the review's two checks, after the retrospective review of
#571 (review 7409005871), next work item 1: "Check the generic point at the one-star identity 2→2
against the discrete split (two correct forks, not one class per star), and a matched star with
individually compatible but jointly incompatible output consumer." Nothing imports it, no statement
of any module is changed here, and every declaration is in the namespace
`ContextualSufficiencyMixed`. **Status: both fixtures are proved, as stated, and neither was found
false: `genericPointForks` and `jointlyIncompatible`.**

**What it proves.**
- *The fixtures*: the one-star identity `[(x, x)]` of `2` is an arrow `2 → 2` of the fragment
  (`inFragment_of_caseConditions`), and the discrete split `[+o(inl ⋆)] + [+o(inr ⋆)]` an
  exhaustive disjoint split (CoPoints' fixtures). The star's output `x` meets every consumer, so
  at every test of `[(x, x)]` against a split there is no lone consumer, and a matched star has no
  leg.
- *The generic point: two forks* (`genericPointForks_holds`): at `[−i(x)] ⊎ ([+o(inl ⋆)] +
  [+o(inr ⋆)] ⊎ ∅)`, `x : 2`, the star matches the point, and `x = x` with `x = inl ⋆`, and with
  `x = inr ⋆`, each have a joint solution: two joint forks, read off `mixedCensus_holds`, so two
  classes at one star, each a fork with the point copied into it, not one class per star.
- *A jointly incompatible pair* (`jointlyIncompatible_holds`): at the point `inl y`, `y : 1`, the
  star matches the point (`x ~ inl y`) and its output meets the consumer `inr ⋆` (`x ~ inr ⋆`), but
  `x = inl y` and `x = inr ⋆` have no joint solution, `inl` and `inr` never unifying: one joint
  fork, with `inl ⋆`, so one class, and the consumer `inr ⋆`, which only that pair reaches, lies in
  no class (the census's last clause).

**Source contract.** The statements are `CaseTyped.ContextualSufficiencyMixed`'s; its source
contract is theirs. The facts used, besides the proofs module's (`mixedCensus_holds`): from #557
(`CaseTyped.ConstantSplitCensusProofs`): `genValues_two` (l. 238); from #564
(`CaseTyped.ContextualSufficiencyProofs`): `inFragment_of_caseConditions` (l. 520); from R_c⁺:
`Fixtures.wellSorted_inl_inr` and `Fixtures.disjoint_inl_inr` (`CaseTyped.CoPoints`, ll. 994 and
1002), `mem_genValues_iff` (`CaseTyped.PointBiorthogonals`, l. 179), `inT_X`
(`CaseTyped.CopyLawExecutions`, l. 583), `inlTerm_ne_inrTerm` (`CaseTyped.Exactness`, l. 1237) and
`sortInhabited_gen` (`CaseTyped.Sorts`, l. 961); from R00: `unifiable_X` (`LocalisedStellar.Core`,
l. 514).

**What is not claimed.** Nothing beyond the arrow, the split and the two points named.

**Choices made here.**
- *The fixtures are the specification's*: #570's `idTwo` and `discreteTwo`, with the points `x`
  and `inl y` inline.
- *The indices are counted by explicit bijections* with `Fin 2` and `Fin 1`, the legs and the lone
  consumers being empty for `[(x, x)]` (`idTwo_noLeg`, `idTwo_noLone`).
- *The private helpers copy the calibrations' of #570 and #571* (`isValue_two_cases`,
  `getElem?_single`, `getElem?_pair`, `isSplit_discreteTwo`, `indexBijectionOf`, and the
  conditions of a one-star presentation, `caseConditions_oneStar` there), private there;
  calibration modules cannot be imported.

**Choice.** Both fixtures use `Classical.choice`, through the class carrier, the census and #564's
`inFragment_of_caseConditions`. The helpers are private, so not probed.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Calibration, proved:
`genericPointForks_holds` and `jointlyIncompatible_holds` (G1.eqc, given S0.* and L.hMGU). The
private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyMixedProofs`, for the census, and through it the
statements, #570's fixtures and the lemmas above. Nothing imports this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyMixed

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull

/-! ## Terms, values and lists -/

section Terms

/-- The values of `2` are `inl ⋆` and `inr ⋆` (a private helper; #566's, #570's and #571's
calibrations', private there). -/
private theorem isValue_two_cases {c : Term signature}
    (hc : IsValue genSignature Fixtures.two c) : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by
  have h := mem_genValues_iff.mpr hc
  rw [genValues_two] at h
  simpa using h

/-- The element at `j` of a one-element and of a two-element list (private helpers; #570's and
#571's calibrations', private there). -/
private theorem getElem?_single {α : Type} {a x : α} {j : Nat} (h : [a][j]? = some x) :
    j = 0 ∧ x = a := by
  match j, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 1, h => simp at h

private theorem getElem?_pair {α : Type} {a b x : α} {j : Nat} (h : [a, b][j]? = some x) :
    (j = 0 ∧ x = a) ∨ (j = 1 ∧ x = b) := by
  match j, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2, h => simp at h

/-- A bijection from an index onto the classes (a private helper; #570's and #571's
`indexBijection`, private there). -/
private noncomputable def indexBijectionOf {α β : Type} (cls : α → β) (hs : ∀ d, ∃ i, d = cls i)
    (hi : ∀ i i', cls i = cls i' → i = i') : IndexBijection α β where
  forward := cls
  backward d := Classical.choose (hs d)
  leftInv i := hi _ _ (Classical.choose_spec (hs (cls i))).symm
  rightInv d := (Classical.choose_spec (hs d)).symm

end Terms

/-! ## The fixtures -/

section Fixtures

/-- **The one-star identity `[(x, x)]` of `2`** (a private helper; #571's calibration's
`caseConditions_oneStar`, private there, at `t = x`): one typed case, `x : 2`, determinate, whose
guard matches every value. -/
private theorem caseConditions_idTwo : CaseConditions Fixtures.two Fixtures.two idTwo where
  nonempty := List.cons_ne_nil _ _
  typed := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨_, inT_X (sortInhabited_gen Fixtures.two), inT_X (sortInhabited_gen Fixtures.two)⟩
  determinate := by
    intro q hq x hx
    rw [List.mem_singleton.mp hq] at hx ⊢
    exact hx
  disjoint := by
    intro k k' q q' hk hk' hne
    have h1 := (List.getElem?_eq_some_iff.mp hk).1
    have h2 := (List.getElem?_eq_some_iff.mp hk').1
    simp only [List.length_cons, List.length_nil] at h1 h2
    omega
  exhaustive := fun c _ => ⟨_, List.mem_cons_self, LocalisedStellar.unifiable_X c⟩

private theorem inFragment_idTwo : InFragment Fixtures.two Fixtures.two idTwo :=
  inFragment_of_caseConditions caseConditions_idTwo

/-- **The discrete split of `2` is an exhaustive disjoint split** (a private helper; #570's and
#571's calibrations' `isSplit_discreteTwo`, private there). -/
private theorem isSplit_discreteTwo : IsSplit Fixtures.two discreteTwo := by
  refine ⟨List.cons_ne_nil _ _, Fixtures.wellSorted_inl_inr, Fixtures.disjoint_inl_inr,
    fun v hv => ?_⟩
  rcases isValue_two_cases hv with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Term.var, (fun _ _ h => by simp at h), Term.subst_var _⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Term.var,
      (fun _ _ h => by simp at h), Term.subst_var _⟩

/-- At `[(x, x)]` a matched star has no leg (a private helper): the only star is matched. -/
private theorem idTwo_noLeg {p : Term signature} {G : GuardFamily genSignature}
    (hm : MatchesAt idTwo p 0) (q : LegIndex idTwo p G) : False := by
  obtain ⟨⟨j, s⟩, hnm, r, h, hj, -⟩ := q
  obtain ⟨rfl, -⟩ := getElem?_single hj
  exact hnm hm

/-- At `[(x, x)]` no consumer is lone (a private helper): the output `x` meets every guard. -/
private theorem idTwo_noLone {G : GuardFamily genSignature} (s : LoneIndex idTwo G) : False := by
  obtain ⟨s, hs, hno⟩ := s
  exact hno 0 ⟨_, G[s], rfl, List.getElem?_eq_getElem hs, LocalisedStellar.unifiable_X _⟩

end Fixtures

/-! ## The generic point: two forks -/

section Generic

/-- The joint forks of the generic point (a private helper): the star with each consumer. -/
private theorem jointFork_generic (k s : Nat) :
    JointFork idTwo X discreteTwo k s ↔ k = 0 ∧ (s = 0 ∨ s = 1) := by
  constructor
  · rintro ⟨q, h, hq, hh, -⟩
    refine ⟨(getElem?_single hq).1, ?_⟩
    rcases getElem?_pair hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨_, _, rfl, rfl, fun _ => inlTerm unitTerm, fun _ => inlTerm unitTerm, Term.var, rfl,
        (Term.subst_var _).symm⟩
    · exact ⟨_, _, rfl, rfl, fun _ => inrTerm unitTerm, fun _ => inrTerm unitTerm, Term.var, rfl,
        (Term.subst_var _).symm⟩

/-- **The generic point at the one-star identity of `2` against the discrete split: two forks,
proved** (calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement `genericPointForks`):
the fixtures, and the test, a mixed test (`x : 2`, `inT_X`); the joint forks are the star with
each consumer (`jointFork_generic`); by `mixedCensus_holds` the classes are in bijection with the
index, whose forks are those two pairs, with no leg (the star is matched) and no lone consumer
(the output `x` meets both): two classes, each the star's fork with the point and one consumer.
Choice: through the class carrier. -/
theorem genericPointForks_holds : genericPointForks := by
  have hp : InT genSignature (fun y => if y = 0 then some Fixtures.two else none) Fixtures.two X :=
    inT_X (sortInhabited_gen Fixtures.two)
  have hm : MatchesAt idTwo X 0 := ⟨_, rfl, LocalisedStellar.unifiable_X X⟩
  refine ⟨inFragment_idTwo, isSplit_discreteTwo, ⟨_, X, discreteTwo, hp, isSplit_discreteTwo, rfl⟩,
    rfl, jointFork_generic, fun Asel hA => ?_⟩
  obtain ⟨-, -, hcen⟩ := mixedCensus_holds Fixtures.two Fixtures.two idTwo inFragment_idTwo _ X hp
    discreteTwo isSplit_discreteTwo
  obtain ⟨-, cls, hs, hi, hfk, -⟩ := hcen Asel hA
  have hlt : ∀ q : ForkIndex idTwo X discreteTwo, q.1.2 < 2 := fun q => by
    rcases ((jointFork_generic _ _).mp q.2).2 with h | h <;> omega
  let fwd : MixedIndex idTwo X discreteTwo → Fin 2
    | Sum.inl q => ⟨q.1.2, hlt q⟩
    | Sum.inr (Sum.inl q) => (idTwo_noLeg hm q).elim
    | Sum.inr (Sum.inr s) => (idTwo_noLone s).elim
  let bwd : Fin 2 → MixedIndex idTwo X discreteTwo := fun k =>
    Sum.inl ⟨(0, k.val), (jointFork_generic 0 k.val).mpr ⟨rfl, by omega⟩⟩
  have hidx : IndexBijection (MixedIndex idTwo X discreteTwo) (Fin 2) :=
    ⟨fwd, bwd, fun i => ?_, fun k => rfl⟩
  · refine ⟨⟨(indexBijectionOf cls hs hi).symm.trans hidx⟩, fun d => ?_⟩
    obtain ⟨i, rfl⟩ := hs d
    rcases i with ⟨⟨k, s⟩, hJ⟩ | (q | s)
    · obtain ⟨rfl, rfl | rfl⟩ := (jointFork_generic k s).mp hJ
      · exact .inl (hfk ⟨(0, 0), hJ⟩).1
      · exact .inr (hfk ⟨(0, 1), hJ⟩).1
    · exact (idTwo_noLeg hm q).elim
    · exact (idTwo_noLone s).elim
  · rcases i with ⟨⟨k, s⟩, hJ⟩ | (q | s)
    · obtain ⟨rfl, -⟩ := (jointFork_generic k s).mp hJ
      rfl
    · exact (idTwo_noLeg hm q).elim
    · exact (idTwo_noLone s).elim

end Generic

/-! ## A jointly incompatible pair -/

section Incompatible

/-- The point `inl y` does not jointly fork with the consumer `inr ⋆` (a private helper): `x` would
be both `inl` and `inr`. -/
private theorem not_jointFork_inl_inr : ¬ JointFork idTwo (inlTerm X) discreteTwo 0 1 := by
  rintro ⟨q, h, hq, hh, σ, ρ, τ, e1, e2⟩
  obtain ⟨-, rfl⟩ := getElem?_single hq
  rcases getElem?_pair hh with ⟨h0, -⟩ | ⟨-, rfl⟩
  · exact absurd h0 (by decide)
  · exact inlTerm_ne_inrTerm (u := Term.subst ρ X) (u' := Term.subst τ unitTerm) (e1.symm.trans e2)

/-- The joint forks of the point `inl y` (a private helper): the star with `inl ⋆` only. -/
private theorem jointFork_inl (k s : Nat) :
    JointFork idTwo (inlTerm X) discreteTwo k s ↔ k = 0 ∧ s = 0 := by
  constructor
  · intro hJ
    obtain ⟨q, h, hq, hh, -⟩ := id hJ
    obtain ⟨rfl, -⟩ := getElem?_single hq
    refine ⟨rfl, ?_⟩
    rcases getElem?_pair hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd hJ not_jointFork_inl_inr
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, rfl, rfl, fun _ => inlTerm unitTerm, fun _ => unitTerm, Term.var, rfl,
      (Term.subst_var _).symm⟩

/-- **A matched star with an individually compatible but jointly incompatible consumer, proved**
(calibration; ledger G1.eqc, given S0.* and L.hMGU; the statement `jointlyIncompatible`): the
fixtures, and the test, a mixed test (`inl y`, `y : 1`); the star matches `inl y` and its output
meets `inr ⋆` (`unifiable_X`), but no joint solution sends `x` to both `inl` and `inr`
(`not_jointFork_inl_inr`); the only joint fork is the star with `inl ⋆` (`jointFork_inl`); by
`mixedCensus_holds` the classes are in bijection with the index, one fork and no leg or lone
consumer: one class, the fork with `inl ⋆`; and the consumer `inr ⋆`, which only the star's output
meets, lies in no class (the census's last clause). Choice: through the class carrier. -/
theorem jointlyIncompatible_holds : jointlyIncompatible := by
  have hp : InT genSignature (fun y => if y = 0 then some .one else none) Fixtures.two
      (inlTerm X) :=
    InTWith.inl (inT_X (sortInhabited_gen .one))
  have hm : MatchesAt idTwo (inlTerm X) 0 := ⟨_, rfl, LocalisedStellar.unifiable_X _⟩
  have hmeet : OutputMeets idTwo discreteTwo 0 1 :=
    ⟨_, _, rfl, rfl, LocalisedStellar.unifiable_X _⟩
  refine ⟨inFragment_idTwo, isSplit_discreteTwo,
    ⟨_, inlTerm X, discreteTwo, hp, isSplit_discreteTwo, rfl⟩, hm, hmeet, not_jointFork_inl_inr,
    jointFork_inl, fun Asel hA => ?_⟩
  obtain ⟨-, -, hcen⟩ := mixedCensus_holds Fixtures.two Fixtures.two idTwo inFragment_idTwo _
    (inlTerm X) hp discreteTwo isSplit_discreteTwo
  obtain ⟨-, cls, hs, hi, hfk, -, -, -, hnc⟩ := hcen Asel hA
  let bwd : Fin 1 → MixedIndex idTwo (inlTerm X) discreteTwo := fun _ =>
    Sum.inl ⟨(0, 0), (jointFork_inl 0 0).mpr ⟨rfl, rfl⟩⟩
  have hidx : IndexBijection (MixedIndex idTwo (inlTerm X) discreteTwo) (Fin 1) :=
    ⟨fun _ => 0, bwd, fun i => ?_, fun k => Fin.ext (by have := k.isLt; omega)⟩
  · refine ⟨⟨(indexBijectionOf cls hs hi).symm.trans hidx⟩, fun d => ?_, fun d L m hd => ?_⟩
    · obtain ⟨i, rfl⟩ := hs d
      rcases i with ⟨⟨k, s⟩, hJ⟩ | (q | s)
      · obtain ⟨rfl, rfl⟩ := (jointFork_inl k s).mp hJ
        exact (hfk ⟨(0, 0), hJ⟩).1
      · exact (idTwo_noLeg hm q).elim
      · exact (idTwo_noLone s).elim
    · refine hnc 1 ⟨0, hmeet⟩ (fun k hk => ?_) d L m hd
      obtain ⟨q, h, hq, -⟩ := hk
      obtain ⟨rfl, -⟩ := getElem?_single hq
      exact ⟨hm, not_jointFork_inl_inr⟩
  · rcases i with ⟨⟨k, s⟩, hJ⟩ | (q | s)
    · obtain ⟨rfl, rfl⟩ := (jointFork_inl k s).mp hJ
      rfl
    · exact (idTwo_noLeg hm q).elim
    · exact (idTwo_noLone s).elim

end Incompatible

end ContextualSufficiencyMixed

end TranscendentalSyntax.MLL.CaseTyped
