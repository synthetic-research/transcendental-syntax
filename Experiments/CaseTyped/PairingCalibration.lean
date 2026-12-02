import Experiments.CaseTyped.ProductPairing
import Experiments.CaseTyped.LiteralCalibration
import Experiments.CaseTyped.ProvenanceCalibration

/-!
# R_c⁺: calibration of the pairing by execution

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the regression of `CaseTyped.ProductPairing`
that R7 asks for, the smallest nontrivial pairing, with existence and counts: the review of #511,
item 6, "construct pairing of independently supplied case-defined f,g by actual execution,
establish compatible branch-pair occurrence correspondence"; the review of #507, §6, "with actual
execution existence". The review of #519, item 6, adds four fixtures, which "cover the new
two-location/compatibility generality" and calibrate η's domain, and its item 1 a regression of
the operands' scoping. Nothing imports it.

**What it proves.**
- *Two case-defined arrows `2 → 2`, by cases* (`calSplit`, with `calInj`): `calSplit b₀ b₁` is
  `[+i(inl(x)), −o(calInj b₀ x)] ⊎ [+i(inr(x)), −o(calInj b₁ x)]`, the identity for `false, true`,
  `CaseTyped.LiteralCalibration`'s `calSplitIdentity` (`calSplitIdentity_eq`), and the swap for
  `true, false`. Each is a case-defined arrow `2 → 2` (`calSplit_caseArrow`) relating `inl(⋆)` to
  `calInj b₀ ⋆` and `inr(⋆)` to `calInj b₁ ⋆` (`arrowRel_calSplit`); each star relates its guard's
  value only (`starJointRel_calSplitStar`, `calSplit_star`), and a star through `inl(x)` and one
  through `inr(x)` are not compatible (`not_pairStarRel_calSplit`). The one-star lemmas:
  `calSplit_rayRef`, `occurs_calSplit`, `calSplit_apply`, `calSplitCtx`, `inT_calInj`,
  `subst_calInj`, `hasVar_calInj`, `isValue_calInj` and `calSplit_star_typed`.
- *The pairing `⟨id, swap⟩ : 2 → 2 × 2`* (`calPairing_idSwap`), of two independently supplied,
  distinct arrows with the same guards:
  - *existence*, under `HMGU`: an `f × g` and a pairing execution (`exists_pairingExecution`);
  - *four occurrences of every `f × g`*, without `HMGU`: one for each ordered pair of a star of the
    identity and a star of the swap, the four distinct and no other (`prodOf_bijection`), the
    crossed pairs included;
  - *two occurrences of every pairing execution*, for every `f × g`: the compatible pairs, `inl`
    with `inl` and `inr` with `inr` (`pairing_bijection`, `not_pairStarRel_calSplit`), relating
    `inl(⋆)` to `pair(inl(⋆), inr(⋆))` only and `inr(⋆)` to `pair(inr(⋆), inl(⋆))` only;
  - *closure*: every pairing execution is a case-defined arrow `2 → 2 × 2` with exactly these two
    pairs (`pairing_caseArrow_arrowTyping`).
  It is the smallest case in which the diagonal discards pairs of `f × g` (by hand, not in Lean):
  an arrow with one star is exhaustive with one guard, which every value of `A` meets, so all its
  pairs are compatible; with two stars each, `A` has two values at least, as `2` has.
- *The fixtures of the review of #519* (item 6), on #495's ground splits (`groundSplit`): their
  relations with closed outputs (`arrowRel_groundSplit_closed`), their shape
  (`rcShaped_groundSplit_closed`) and the joint relation of a pair of their stars, read off the
  two lists of guards (`pairStarRel_groundSplit_iff`). Each fixture states existence, under
  `HMGU`, apart from its clauses about every execution, which take none.
  - *Outputs of different sorts, and one generic branch against two split branches*
    (`calPairing_heterogeneous`): `⟨id_2, !_2⟩ : 2 → 2 × 1`, with the generic identity
    `[+i(x), −o(x)]` (`Fixtures.idArrow`, `starJointRel_idArrow`) and the two-branch split to `1`
    (HD3e's `calCollapseSplit`). `2 ≠ 1`; every `f × g` has exactly two occurrences; every pairing
    execution is a case-defined arrow `2 → 2 × 1` relating each `x` to `pair(x, ⋆)` only, with
    exactly two occurrences, the generic star used at each of the two guards.
  - *Swapped indices* (`calPairing_swappedIndices`): the identity of `2` split in the order
    `inl ⋆`, `inr ⋆` (`calEtaTwo`) against the same split in the order `inr ⋆`, `inl ⋆`
    (`calEtaTwoSwapped`). The compatible pairs of stars are exactly `(0, 1)` and `(1, 0)`; every
    `f × g` has four occurrences; every pairing execution has two, which `pairing_bijection`'s
    correspondence sends to `(0, 1)` and `(1, 0)`, with their relations. The compatible keys are
    off the diagonal.
  - *No compatible pair* (`calPairing_disjointDomains`): two non-empty partial R_c-shaped factors
    with the guards `inl ⋆` and `inr ⋆` (`calInlBranch`, `calInrBranch`), neither a member. Every
    `f × g` has one occurrence; every pairing execution has none, and is neither a member of
    `⊢ 2^⊥, 1 × 1` nor a case-defined arrow.
  - *η fails outside functions* (`calPairing_etaFails`): the one-star member
    `[+i(⋆), −o(pair(x, x))] : 1 → 2 × 2` (`calSharedPair`) has the diagonal relation
    (`instanceSet_pairXX_iff`) and is not case-defined; every pairing execution of every composite
    of it with `π₁` and every composite with `π₂` (`composite_oneStar_projArrow`) has the full
    square as its relation, so is not `≃_c` to it.
- *The scoping regression of the review of #519* (item 1; `calPairing_sameVariables`): the pairing
  of #497's `f = [+i(x), −o(y)] : 1 → 2` (`calFreshOutput`) with itself, two operands with the same
  sites and the same variables. Under `HMGU` an `f × f` and a pairing execution exist; every
  pairing execution relates `⋆` to `pair(b, b')` for all values `b` and `b'` of `2` and to nothing
  else, `pair(inl ⋆, inr ⋆)` among them: the two copies of `y` are two variables.

**Source contract.**
- The reviews of #511, item 6, and of #507, §6, quoted above.
- The DT/GC record 7236434619, §3, ll. 98–101: `Diag` and the joint refinement are supplied. DT's
  report, l. 58: "Diag_B∘f and (f×f)∘Diag_A are analogous, with outputs pair(t_k, t_k) and
  pair(t_k, t̃_k)"; with `g` for the second `f`, the outputs are `pair(f x, g x)`. The DT/GC record,
  §2, ll. 85–86: among members "× is monoidal, not a product", and "The comonoid morphisms are
  exactly the functions", which `calPairing_etaFails` calibrates.
- The review of #519, item 6: "Add a heterogeneous-output fixture (B ≠ C) and unequal splits (e.g.
  one generic branch and two split branches, or swapped occurrence indices so compatible keys are
  off-diagonal), plus nonempty partial shaped factors with disjoint guard domains giving zero
  pairing occurrences. These cover the new two-location/compatibility generality; latter not a
  member or CaseArrow, no claim of empty source formation. Also calibrate η failure outside
  functionality: the single fresh output pair with shared variable has diagonal relation, but
  pairing its two independent projections gives full square (use existing #495/#511 results, do
  not infer raw execution existence without witnesses/HMGU)." Its item 1: "Use independently
  scoped variables even when the operands' external site labels and local variable names
  coincide."
- DT's report, §1.5, l. 222, for the ground splits (#495, `CaseTyped.Realisation`); HD4e,
  #58 comment 7327782545, for the composition of per-star arrows (#503,
  `composite_perStarArrows`), which `composite_oneStar_projArrow` reads at the fixed typing.

**What is not claimed.** Minimality among all pairings, beyond the remark above; β, η and the
universal property on the fixtures, which `CaseTyped.ProductPairing` and
`CaseTyped.ProductUniversal` prove in general; any presentation up to `~ps`; any type beyond the
fixtures'. For `calPairing_disjointDomains`, nothing about an empty source type: the source is `2`,
and the pairing there is the empty constellation, which is no arrow. For `calPairing_etaFails`, no
execution is inferred without its witnesses: the composites and the pairings are supplied, and
their existence is a clause of its own, under `HMGU`; nor is a product among members claimed or
refuted beyond this one failure of η.

**Choices made here.**
- *The arrows*: the splits by cases on `2 = 1 + 1` (`Fixtures.two`), with the guards `inl(x)` and
  `inr(x)`: the identity, #511's `calSplitIdentity`, and the swap. They differ, so they are
  independent, and each guard of one meets exactly one guard of the other.
- *The placement*: the arrows and the pairing at `arrowTyping`, the atoms `0` and `1`; `f × g` and
  the cut at `CaseTyped.ProductPairing`'s sites, with the cut atom `0`.
- *Counts* are stated as lists of distinct occurrences that exhaust them, and the two occurrences'
  relations as their stars' joint relations.
- *The fixtures' operands are #495's ground splits*, one star for each closed guard of a list, in
  the list's order, so that a split's branches can be listed in either order and a partial split
  written down; and, for a generic branch, the identity `Fixtures.idArrow`. An operand that the
  calibration modules already have is taken from them, with its lemmas, not written again: HD3e's
  `calCollapseSplit` (#501) and #497's `calEtaTwo` and `calFreshOutput`. The four written here are
  the two one-branch splits (`calInlBranch`, which is #492's `calPartialArrow` as a ground split,
  and `calInrBranch`), `calEtaTwo` in the other order and the shared pair. The review's "unequal
  splits" is read both ways: one generic branch against two split branches
  (`calPairing_heterogeneous`, which is also the fixture with `B ≠ C`), and swapped indices
  (`calPairing_swappedIndices`).
- *η's failure* is stated for the arrow of one star at `1 → 2 × 2`, the smallest with two outputs
  for one input, and for composites and pairings by execution, at the fixed typing. Its composites
  with the projections are read through #503's per-star composition, since `h` is not
  case-defined; `≃_c` fails by D1-b. #511's `calFreshArrow_two_prod` is the same separation in the
  `×` form of the copy law, at other sites; it is cited, not used.
- *The scoping regression pairs one constellation with itself*, so that the sites and the variable
  names coincide literally, and takes one whose output is a fresh variable, where a shared scope
  would change the relation: it would give the diagonal, two pairs, instead of the square, four.
  That a shared scope gives the diagonal is by hand; Lean states the square. The operand is #497's
  fixture `calFreshOutput`, with its shape and its relation (`calFreshOutput_rcShaped`,
  `calFreshOutput_arrowRel`): no new operand is written for it.

**Choice.** `calSplit_caseArrow` uses `Classical.choice`, through IC6 and the determinacy
criterion, and `calPairing_idSwap` through executions, the correspondences and closure; so do the
four fixtures `calPairing_heterogeneous`, `calPairing_swappedIndices`, `calPairing_disjointDomains`
and `calPairing_etaFails`, the regression `calPairing_sameVariables`, and
`composite_oneStar_projArrow` (through `CompositeExecution`); `starJointRel_idArrow` uses it
through the identity's membership. The others use none: `calInj`,
`calSplit`, `calSplitIdentity_eq`, `calSplit_rayRef`, `occurs_calSplit`, `calSplit_apply`,
`calSplitCtx`, `inT_calInj`, `subst_calInj`, `hasVar_calInj`, `isValue_calInj`,
`calSplit_star_typed`, `arrowRel_calSplit`, `starJointRel_calSplitStar`, `calSplit_star`,
`not_pairStarRel_calSplit`, `arrowRel_groundSplit_closed`, `rcShaped_groundSplit_closed`,
`pairStarRel_groundSplit_iff`, `instanceSet_pairXX_iff` and the data `calInlBranch`,
`calInrBranch`, `calEtaTwoSwapped` and `calSharedPair`.

**Ledger** (plan §4). Scope: base.
- Calibration (G1.comp): `calPairing_idSwap`, `calPairing_heterogeneous`,
  `calPairing_swappedIndices`, `calPairing_disjointDomains`, `calPairing_etaFails` and
  `calPairing_sameVariables` (given S0.*, S1.syntax, S1.wire and L.hMGU: each composes with the
  supplied `Diag_A` and joint refinement, executes wired cuts and asks for `HMGU`);
  `calSplitIdentity_eq`, `calSplit_star_typed`, `arrowRel_calSplit`, `calSplit_caseArrow`,
  `starJointRel_calSplitStar`, `calSplit_star` and `not_pairStarRel_calSplit` (given S0.*); the
  data `calInj`, `calSplit`, `calSplitCtx`, `calInlBranch`, `calInrBranch`, `calEtaTwoSwapped` and
  `calSharedPair`.
- Support, proved: `calSplit_rayRef`, `occurs_calSplit`, `calSplit_apply`,
  `arrowRel_groundSplit_closed`, `rcShaped_groundSplit_closed`, `pairStarRel_groundSplit_iff` and
  `starJointRel_idArrow` (S0.sequent), `inT_calInj` (S0.universe), `subst_calInj` and
  `hasVar_calInj` (L.encoding), `isValue_calInj` and `instanceSet_pairXX_iff` (S0.pres), and
  `composite_oneStar_projArrow` (S0.exec).
- Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ProductPairing`, for the pairing (`ProdOf`, `PairingExecution`,
`PairStarRel`, `exists_pairingExecution`, `prodOf_bijection`, `pairing_bijection`,
`pairing_caseArrow_arrowTyping`); through it `CaseTyped.ArrowCategory` (`arrowTyping`),
`CaseTyped.LiteralCopyLaw` (`determinate_iff_outputs`) and the foundation (`Fixtures.stars`,
`Fixtures.two`, `rcShaped_of_arrowShape`, `arrowSequent_iff_exhaustiveAt`,
`exhaustiveAt_iff_arrowRel`), `CaseTyped.Realisation` (#495's `groundSplit`,
`rcShaped_groundSplit`, `arrowRel_groundSplit_iff`), `CaseTyped.Composition` (#503's
`composite_perStarArrows`, `idArrow_apply`), `CaseTyped.Members` (D1-a,
`rcShaped_of_arrowSequent`) and `CaseTyped.ProductExecutions` (`diagCtx`, and the projections
`projArrow`, `projSort` and `arrowRel_projArrow`).
`CaseTyped.LiteralCalibration`, for `calSplitIdentity` and `not_unifiable_inl_inr`.
`CaseTyped.ProvenanceCalibration`, for a ground split's star relation
(`starJointRel_groundSplit_iff`) and HD3e's split `calCollapseSplit`, with
`calCollapseSplit_caseArrow` and `calCollapseSplit_arrowRel`; and through it
`CaseTyped.CompositionCalibration` (`calEtaTwo`, and #497's fresh output `calFreshOutput`, with
`calFreshOutput_rcShaped` and `calFreshOutput_arrowRel`, the scoping regression's operand).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The splits on `1 + 1` by cases -/

/-- **`inl(u)` or `inr(u)`** (calibration; ledger G1.comp): `inr` for `true`. -/
def calInj (b : Bool) (u : Term signature) : Term signature :=
  if b then inrTerm u else inlTerm u

/-- **A split on `1 + 1` by cases**, `[+i(inl(x)), −o(calInj b₀ x)]` and
`[+i(inr(x)), −o(calInj b₁ x)]` (calibration; ledger G1.comp): the identity for `b₀ = false` and
`b₁ = true` (`calSplitIdentity_eq`), the swap for `b₀ = true` and `b₁ = false`. Two stars, pad-free
and determinate, with the guards `inl(x)` and `inr(x)`. -/
def calSplit (b₀ b₁ : Bool) : RawConstellation signature :=
  Fixtures.stars [[Fixtures.plusRay (rootSite 0) (inlTerm X),
      Fixtures.minusRay (rootSite 1) (calInj b₀ X)],
    [Fixtures.plusRay (rootSite 0) (inrTerm X), Fixtures.minusRay (rootSite 1) (calInj b₁ X)]]

/-- **`calSplitIdentity` (`CaseTyped.LiteralCalibration`) is the split `false, true`**
(calibration; ledger G1.comp), by definition. -/
theorem calSplitIdentity_eq : calSplitIdentity = calSplit false true := rfl

section Splits

variable {b₀ b₁ : Bool}

/-- **The rays of a split** (support; ledger S0.sequent): `+i(inl(x))`, `−o(calInj b₀ x)`,
`+i(inr(x))` and `−o(calInj b₁ x)`, at stars `0` and `1`. -/
theorem calSplit_rayRef {k p : Nat} {x : Term signature}
    (h : (calSplit b₀ b₁).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm X)) ∨
      (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) (calInj b₀ X)) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm X)) ∨
      (k = 1 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) (calInj b₁ X)) := by
  match k, p, h with
  | 0, 0, h => exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
  | 0, 1, h => exact .inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
  | 1, 0, h => exact .inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 1, 1, h => exact .inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 0, n + 2, h => exact absurd h (by simp [calSplit, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef, listStar]; intro h; omega)
  | 1, n + 2, h => exact absurd h (by simp [calSplit, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef, listStar]; intro h; omega)
  | k + 2, p, h => exact absurd h (by simp [calSplit, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef])

/-- **A split has the stars `0` and `1`** (support; ledger S0.sequent). -/
theorem occurs_calSplit {k : Nat} (hk : Occurs (calSplit b₀ b₁) k) : k = 0 ∨ k = 1 := by
  match k, hk with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | k + 2, hk => exact absurd hk (by simp [Occurs, calSplit, Fixtures.stars,
      RawConstellation.ofList])

/-- **The two stars of a split** (support; ledger S0.sequent). -/
theorem calSplit_apply {k : Nat} {s : RawStar signature} (h : calSplit b₀ b₁ k = some s) :
    (k = 0 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) (inlTerm X),
        LocalisedStellar.siteRay false (rootSite 1) (calInj b₀ X)]) ∨
      (k = 1 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) (inrTerm X),
        LocalisedStellar.siteRay false (rootSite 1) (calInj b₁ X)]) := by
  match k, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | k + 2, h => simp [calSplit, Fixtures.stars, RawConstellation.ofList] at h

/-- **The context of a split's star** (calibration; ledger G1.comp): `x : 1`. -/
def calSplitCtx : SortCtx genSignature := fun n => if n = 0 then some .one else none

/-- **`calInj b x` is a term of `2` in the context `x : 1`** (support; ledger S0.universe). -/
theorem inT_calInj (b : Bool) : InT genSignature calSplitCtx Fixtures.two (calInj b X) := by
  cases b
  · exact .inl (.var ⟨rfl, sortInhabited_gen _⟩)
  · exact .inr (.var ⟨rfl, sortInhabited_gen _⟩)

/-- **Substitution commutes with `calInj`** (support; ledger L.encoding). -/
theorem subst_calInj (b : Bool) (σ : Nat → Term signature) (u : Term signature) :
    Term.subst σ (calInj b u) = calInj b (Term.subst σ u) := by
  cases b <;> rfl

/-- **The variables of `calInj b u` are those of `u`** (support; ledger L.encoding). -/
theorem hasVar_calInj {b : Bool} {u : Term signature} {x : Nat} :
    (calInj b u).HasVar x ↔ u.HasVar x := by
  cases b
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .inl)⟩, h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, lt_arity_of_six_le (GenCtor.six_le_symbol .inr)⟩, h⟩⟩

/-- **`inl(⋆)` and `inr(⋆)` are values of `2`** (support; ledger S0.pres). -/
theorem isValue_calInj (b : Bool) : IsValue genSignature Fixtures.two (calInj b unitTerm) := by
  cases b
  · exact .inl .unit
  · exact .inr .unit

/-- **A split's star is typed** (calibration; ledger G1.comp), its variable at `1`. -/
theorem calSplit_star_typed (π t : Term signature)
    (hπ : InT genSignature calSplitCtx Fixtures.two π)
    (ht : InT genSignature calSplitCtx Fixtures.two t) :
    ∀ j, RayTyped genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      calSplitCtx ((listStar [LocalisedStellar.siteRay true (rootSite 0) π,
        LocalisedStellar.siteRay false (rootSite 1) t]).2 j)
  | ⟨0, _⟩ => .inl ⟨true, rootSite 0, _, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨Fixtures.two, arrowLocation_sortAt_input, hπ⟩⟩
  | ⟨1, _⟩ => .inl ⟨false, rootSite 1, _, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨Fixtures.two, arrowLocation_sortAt_output, ht⟩⟩
  | ⟨n + 2, h⟩ => absurd h (by simp [listStar])

/-- **The relation of a split**: `inl(⋆) ↦ calInj b₀ ⋆` and `inr(⋆) ↦ calInj b₁ ⋆` (calibration;
ledger G1.comp). -/
theorem arrowRel_calSplit (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (rootSite 0)
        (rootSite 1) (calSplit b₀ b₁) x y ↔
      (x = inlTerm unitTerm ∧ y = calInj b₀ unitTerm) ∨
        (x = inrTerm unitTerm ∧ y = calInj b₁ unitTerm) := by
  constructor
  · intro h
    have hx := (isValue_of_arrowRel (A := Fixtures.two) (B := Fixtures.two)
      arrowLocation_sortAt_input arrowLocation_sortAt_output h).1
    obtain ⟨k, s, Γ, hs, -, p, q, π, t, hp, hq, σ, -, rfl, rfl⟩ := h
    rcases calSplit_apply hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hπ : π = inlTerm X := by
        match p, hp with
        | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
        | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
        | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
      have ht : t = calInj b₀ X := by
        match q, hq with
        | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
        | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
        | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
      subst hπ ht
      have hx' : IsValue genSignature Fixtures.two (inlTerm (σ 0)) := hx
      have h0 : σ 0 = unitTerm := eq_unitTerm_of_isValue_one (isValue_inl_inv hx')
      refine .inl ⟨?_, ?_⟩
      · show inlTerm (σ 0) = _
        rw [h0]
      · rw [subst_calInj]
        show calInj b₀ (σ 0) = _
        rw [h0]
    · have hπ : π = inrTerm X := by
        match p, hp with
        | ⟨0, _⟩, hp => exact ((LocalisedStellar.siteRay_inj hp).2.2).symm
        | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)
        | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
      have ht : t = calInj b₁ X := by
        match q, hq with
        | ⟨0, _⟩, hq => exact absurd (LocalisedStellar.siteRay_inj hq).1 (by decide)
        | ⟨1, _⟩, hq => exact ((LocalisedStellar.siteRay_inj hq).2.2).symm
        | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
      subst hπ ht
      have hx' : IsValue genSignature Fixtures.two (inrTerm (σ 0)) := hx
      have h0 : σ 0 = unitTerm := eq_unitTerm_of_isValue_one (isValue_inr_inv hx')
      refine .inr ⟨?_, ?_⟩
      · show inrTerm (σ 0) = _
        rw [h0]
      · rw [subst_calInj]
        show calInj b₁ (σ 0) = _
        rw [h0]
  · have hσ : ClosedSorted genSignature calSplitCtx (fun _ => unitTerm) := fun n s hn => by
      by_cases h0 : n = 0
      · subst h0
        cases hn
        exact .unit
      · simp [calSplitCtx, h0] at hn
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, _, calSplitCtx, rfl,
        calSplit_star_typed _ _ (.inl (.var ⟨rfl, sortInhabited_gen _⟩)) (inT_calInj b₀),
        ⟨0, by simp [listStar]⟩, ⟨1, by simp [listStar]⟩, _, _, rfl, rfl,
        fun _ => unitTerm, hσ, rfl, by rw [subst_calInj]; rfl⟩
    · exact ⟨1, _, calSplitCtx, rfl,
        calSplit_star_typed _ _ (.inr (.var ⟨rfl, sortInhabited_gen _⟩)) (inT_calInj b₁),
        ⟨0, by simp [listStar]⟩, ⟨1, by simp [listStar]⟩, _, _, rfl, rfl,
        fun _ => unitTerm, hσ, rfl, by rw [subst_calInj]; rfl⟩

/-- **A split is a case-defined arrow `2 → 2`** (calibration; ledger G1.comp): arrow-shaped,
typed, with the disjoint guards `inl(x)` and `inr(x)` (`rcShaped_of_arrowShape`), determinate,
its one variable in both payloads (`determinate_iff_outputs`), and exhaustive, so a member (IC6 on
R_c-shaped arrows). -/
theorem calSplit_caseArrow :
    CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 (calSplit b₀ b₁) := by
  have hshape : ArrowShape (rootSite 0) (rootSite 1) (calSplit b₀ b₁) :=
    ⟨fun {k p c ℓ u} h => by
        rcases calSplit_rayRef h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
          obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj e
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩,
      fun k hk => by
        rcases occurs_calSplit hk with rfl | rfl
        · exact ⟨0, _, rfl⟩
        · exact ⟨0, _, rfl⟩,
      fun k hk => by
        rcases occurs_calSplit hk with rfl | rfl
        · exact ⟨1, _, rfl⟩
        · exact ⟨1, _, rfl⟩,
      fun {k p p' c ℓ u u'} h h' => by
        rcases calSplit_rayRef h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
            ⟨rfl, rfl, e⟩ <;>
          rcases calSplit_rayRef h' with ⟨h₁, rfl, e'⟩ | ⟨h₁, rfl, e'⟩ | ⟨h₁, rfl, e'⟩ |
            ⟨h₁, rfl, e'⟩ <;>
          first
            | rfl
            | exact absurd h₁ (by decide)
            | exact absurd ((LocalisedStellar.siteRay_inj e).1.symm.trans
                (LocalisedStellar.siteRay_inj e').1) (by decide)⟩
  have htyped : Typed genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (calSplit b₀ b₁) := fun k s hs => by
    rcases calSplit_apply hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, calSplit_star_typed _ _ (.inl (.var ⟨rfl, sortInhabited_gen _⟩)) (inT_calInj b₀)⟩
    · exact ⟨_, calSplit_star_typed _ _ (.inr (.var ⟨rfl, sortInhabited_gen _⟩)) (inT_calInj b₁)⟩
  have hshaped : RcShaped (arrowTyping Fixtures.two Fixtures.two) (arrowPlacement 0 1)
      (calSplit b₀ b₁) :=
    rcShaped_of_arrowShape rfl rfl hshape htyped ⟨2, fun k hk => by
        rcases occurs_calSplit hk with rfl | rfl <;> decide⟩
      ⟨0, rfl⟩ fun {k k' p p' π π'} hne h h' => by
        rcases calSplit_rayRef h with ⟨rfl, -, e⟩ | ⟨-, -, e⟩ | ⟨rfl, -, e⟩ | ⟨-, -, e⟩ <;>
          rcases calSplit_rayRef h' with ⟨rfl, -, e'⟩ | ⟨-, -, e'⟩ | ⟨rfl, -, e'⟩ |
            ⟨-, -, e'⟩ <;>
          first
            | exact absurd rfl hne
            | exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
            | exact absurd (LocalisedStellar.siteRay_inj e').1 (by decide)
            | (obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
               obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e'
               first
                 | exact not_unifiable_inl_inr
                 | exact fun hu => not_unifiable_inl_inr hu.symm)
  refine ⟨⟨hshaped, (determinate_iff_outputs rfl rfl hshaped).mpr
    fun k p q π t hp hq x hx => ?_⟩, (arrowSequent_iff_exhaustiveAt rfl rfl hshaped).mpr
      ((exhaustiveAt_iff_arrowRel hshape).mpr fun v hv => ?_)⟩
  · have hX : X.HasVar x := by
      rcases calSplit_rayRef hq with ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩
      · exact absurd (LocalisedStellar.siteRay_inj e').1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e'
        exact hasVar_calInj.mp hx
      · exact absurd (LocalisedStellar.siteRay_inj e').1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e'
        exact hasVar_calInj.mp hx
    rcases calSplit_rayRef hp with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
      exact (hasVar_calInj (b := false)).mpr hX
    · exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
      exact (hasVar_calInj (b := true)).mpr hX
    · exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  · rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · rw [eq_unitTerm_of_isValue_one hu]
      exact ⟨_, (arrowRel_calSplit _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
    · rw [eq_unitTerm_of_isValue_one hu]
      exact ⟨_, (arrowRel_calSplit _ _).mpr (.inr ⟨rfl, rfl⟩)⟩

end Splits

/-! ## The smallest nontrivial pairing: `⟨id, swap⟩ : 2 → 2 × 2` -/

/-- **The tuples of a star of a split** (calibration; ledger G1.comp): the star
`[+i(calInj c x), −o(calInj b x)]` relates `calInj c ⋆` to `calInj b ⋆`, and nothing else, `⋆`
being the one value of `1`. -/
theorem starJointRel_calSplitStar (c b : Bool) (v : Nat → Term signature) :
    StarJointRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (rootSite 0) [rootSite 1]
        (listStar [LocalisedStellar.siteRay true (rootSite 0) (calInj c X),
          LocalisedStellar.siteRay false (rootSite 1) (calInj b X)]) v ↔
      v 0 = calInj c unitTerm ∧ v 1 = calInj b unitTerm := by
  constructor
  · rintro ⟨Γ, hΓ, σ, hσ, hin, hout⟩
    have h0 := hin ⟨0, by simp [listStar]⟩ _ rfl
    have h1 := hout 0 (by decide) ⟨1, by simp [listStar]⟩ _ rfl
    have hT := inT_of_rayTyped (arrowLocation_sortAt_input (κ := arrowTyping Fixtures.two
      Fixtures.two) (a := 0) (b := 1)) (hΓ ⟨0, by simp [listStar]⟩)
    have hv : IsValue genSignature Fixtures.two (calInj c (σ 0)) := by
      have hv₀ := isValue_subst_of_closedSorted hσ hT
      rw [subst_calInj] at hv₀
      exact hv₀
    have hu : σ 0 = unitTerm := by
      cases c
      · exact eq_unitTerm_of_isValue_one (isValue_inl_inv hv)
      · exact eq_unitTerm_of_isValue_one (isValue_inr_inv hv)
    rw [subst_calInj] at h0 h1
    exact ⟨h0.symm.trans (by rw [show Term.subst σ X = σ 0 from rfl, hu]),
      h1.symm.trans (by rw [show Term.subst σ X = σ 0 from rfl, hu])⟩
  · rintro ⟨h0, h1⟩
    have hσ : ClosedSorted genSignature calSplitCtx (fun _ => unitTerm) := fun n s hn => by
      by_cases hn0 : n = 0
      · subst hn0
        cases hn
        exact .unit
      · simp [calSplitCtx, hn0] at hn
    refine ⟨calSplitCtx, calSplit_star_typed _ _ (inT_calInj c) (inT_calInj b), fun _ => unitTerm,
      hσ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
    · match j, hj with
      | ⟨0, _⟩, hj =>
          obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
          rw [subst_calInj, h0]
          rfl
      | ⟨1, _⟩, hj => exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      match j, hj with
      | ⟨0, _⟩, hj => exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
      | ⟨1, _⟩, hj =>
          obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
          show Term.subst (fun _ => unitTerm) (calInj b X) = v 1
          rw [subst_calInj, h1]
          rfl
      | ⟨n + 2, h⟩, _ => exact absurd h (by simp [listStar])

/-- **The stars of a split, read through `calInj`** (calibration; ledger G1.comp): the star `k` of
`calSplit b₀ b₁` is `[+i(calInj c x), −o(calInj b x)]`, with `c = false` and `b = b₀` for
`k = 0`, and `c = true` and `b = b₁` for `k = 1`. -/
theorem calSplit_star {b₀ b₁ : Bool} {k : Nat} {s : RawStar signature}
    (h : calSplit b₀ b₁ k = some s) :
    (k = 0 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) (calInj false X),
        LocalisedStellar.siteRay false (rootSite 1) (calInj b₀ X)]) ∨
      (k = 1 ∧ s = listStar [LocalisedStellar.siteRay true (rootSite 0) (calInj true X),
        LocalisedStellar.siteRay false (rootSite 1) (calInj b₁ X)]) :=
  calSplit_apply h

/-- **The pairs of branches with crossed guards are not compatible** (calibration; ledger G1.comp):
the guards `inl(x)` and `inr(x)` meet at no closed value, so `PairStarRel` of the star through
`inl` of one split and the star through `inr` of another has no tuple. -/
theorem not_pairStarRel_calSplit {b₀ b₁ b₀' b₁' : Bool} {k l : Nat} {s₁ s₂ : RawStar signature}
    (hs₁ : calSplit b₀ b₁ k = some s₁) (hs₂ : calSplit b₀' b₁' l = some s₂) (hkl : k ≠ l)
    (v : Nat → Term signature) :
    ¬ PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) s₁ s₂ v := by
  rintro ⟨e₁, e₂, -, h₁, h₂⟩
  rcases calSplit_star hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases calSplit_star hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hkl rfl
  · have r₁ := ((starJointRel_calSplitStar false b₀ _).mp h₁).1
    have r₂ := ((starJointRel_calSplitStar true b₁' _).mp h₂).1
    exact inlTerm_ne_inrTerm (r₁.symm.trans r₂)
  · have r₁ := ((starJointRel_calSplitStar true b₁ _).mp h₁).1
    have r₂ := ((starJointRel_calSplitStar false b₀' _).mp h₂).1
    exact inlTerm_ne_inrTerm (r₂.symm.trans r₁)
  · exact hkl rfl

/-- **The smallest nontrivial pairing of independently supplied arrows, `⟨id, swap⟩ : 2 → 2 × 2`:
existence, four occurrences of `f × g`, two of every pairing execution, and their relations**
(calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #511,
item 6; R7's brief), with `f = calSplit false true`, the identity by cases (`calSplitIdentity`),
and `g = calSplit true false`, the swap by cases, two case-defined arrows `2 → 2` with the same
guards `inl(x)` and `inr(x)`.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`exists_pairingExecution`).
- *Four occurrences of every `f × g`*, with no `HMGU`: one for each ordered pair of the two stars of
  `f` and the two of `g`, the four distinct and no other (`prodOf_bijection`): the joint refinement
  pairs them in all four ways, the crossed pairs included.
- *Two occurrences of every pairing execution*, for every `f × g`: the diagonal cut keeps, of the
  four, the two compatible pairs, `inl` with `inl` and `inr` with `inr`; the crossed pairs have no
  common closed input (`not_pairStarRel_calSplit`, `pairing_bijection`). The first relates
  `inl(⋆)` to `pair(inl(⋆), inr(⋆))` only, the second `inr(⋆)` to `pair(inr(⋆), inl(⋆))` only.
- *The pairing* is a case-defined arrow `2 → 2 × 2` with exactly these two pairs
  (`pairing_caseArrow_arrowTyping`, `arrowRel_calSplit`). -/
theorem calPairing_idSwap :
    (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
        (rootSite 1) (calSplit false true) (calSplit true false) F) ∧
      ∃ P, PairingExecution 0 (calSplit false true) (calSplit true false) P) ∧
    (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        (calSplit false true) (calSplit true false) F →
      ∃ c₀₀ c₀₁ c₁₀ c₁₁ : F.Occurrence, (c₀₀ ≠ c₀₁ ∧ c₀₀ ≠ c₁₀ ∧ c₀₀ ≠ c₁₁ ∧ c₀₁ ≠ c₁₀ ∧
        c₀₁ ≠ c₁₁ ∧ c₁₀ ≠ c₁₁) ∧ ∀ c, c = c₀₀ ∨ c = c₀₁ ∨ c = c₁₀ ∨ c = c₁₁) ∧
    (∀ P, PairingExecution 0 (calSplit false true) (calSplit true false) P →
      ∃ o₀ o₁ : P.Occurrence, o₀ ≠ o₁ ∧ (∀ o, o = o₀ ∨ o = o₁) ∧
        (∀ v, StarJointRel genSignature
            (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
            (rootSite 0) [rootSite 1] (P.starAt o₀) v ↔
          v 0 = inlTerm unitTerm ∧ v 1 = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∧
        ∀ v, StarJointRel genSignature
            (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
            (rootSite 0) [rootSite 1] (P.starAt o₁) v ↔
          v 0 = inrTerm unitTerm ∧ v 1 = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) ∧
    ∀ P, PairingExecution 0 (calSplit false true) (calSplit true false) P →
      CaseArrow (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1 P ∧
        ∀ x y, ArrowRel genSignature
            (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
            (rootSite 0) (rootSite 1) P x y ↔
          (x = inlTerm unitTerm ∧ y = pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) ∨
            (x = inrTerm unitTerm ∧ y = pairTerm (inrTerm unitTerm) (inlTerm unitTerm)) := by
  have hf : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 (calSplit false true) :=
    calSplit_caseArrow
  have hg : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 (calSplit true false) :=
    calSplit_caseArrow
  -- the two stars of each split
  let k₀ : (calSplit false true).Occurrence := ⟨0, rfl⟩
  let k₁ : (calSplit false true).Occurrence := ⟨1, rfl⟩
  let l₀ : (calSplit true false).Occurrence := ⟨0, rfl⟩
  let l₁ : (calSplit true false).Occurrence := ⟨1, rfl⟩
  have hk : ∀ k : (calSplit false true).Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    rcases occurs_calSplit k.property with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hl : ∀ l : (calSplit true false).Occurrence, l = l₀ ∨ l = l₁ := fun l => by
    rcases occurs_calSplit l.property with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hl₀₁ : l₀ ≠ l₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  refine ⟨fun hMGU => ?_, fun F hF => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨⟨F, hF⟩, -, hP⟩ := exists_pairingExecution hMGU hf hg
    exact ⟨⟨F, hF⟩, hP⟩
  · obtain ⟨e, -⟩ := prodOf_bijection SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
      hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg.1.toRcShaped
      (exists_occurs_of_rcShaped hg.1.toRcShaped) hF
    have hback : ∀ c k l, e.forward c = (k, l) → c = e.backward (k, l) := fun c k l h => by
      rw [← h, e.leftInv]
    refine ⟨e.backward (k₀, l₀), e.backward (k₀, l₁), e.backward (k₁, l₀), e.backward (k₁, l₁),
      ⟨fun h => hl₀₁ (congrArg Prod.snd (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hl₀₁ (congrArg Prod.snd (e.backward_injective h))⟩, fun c => ?_⟩
    rcases hk (e.forward c).1 with h₁ | h₁ <;> rcases hl (e.forward c).2 with h₂ | h₂
    · exact .inl (hback c _ _ (Prod.ext h₁ h₂))
    · exact .inr (.inl (hback c _ _ (Prod.ext h₁ h₂)))
    · exact .inr (.inr (.inl (hback c _ _ (Prod.ext h₁ h₂))))
    · exact .inr (.inr (.inr (hback c _ _ (Prod.ext h₁ h₂))))
  · obtain ⟨F, hF, hE⟩ := hP
    obtain ⟨e, he⟩ := pairing_bijection SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
      hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg.1.toRcShaped
      (exists_occurs_of_rcShaped hg.1.toRcShaped) (κ := arrowTyping Fixtures.two
        (.prod Fixtures.two Fixtures.two)) rfl rfl hF hE
    -- the two compatible pairs, and their relations
    have rel₀₀ : ∀ v, PairStarRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        ((calSplit false true).starAt k₀) ((calSplit true false).starAt l₀) v ↔
        v 0 = inlTerm unitTerm ∧ v 1 = pairTerm (inlTerm unitTerm) (inrTerm unitTerm) := by
      intro v
      constructor
      · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
        obtain ⟨h0, he₁⟩ := (starJointRel_calSplitStar false false _).mp h₁
        obtain ⟨-, he₂⟩ := (starJointRel_calSplitStar false true _).mp h₂
        have he₁' : e₁ = calInj false unitTerm := he₁
        have he₂' : e₂ = calInj true unitTerm := he₂
        subst he₁' he₂'
        exact ⟨h0, hv1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨calInj false unitTerm, calInj true unitTerm, h1,
          (starJointRel_calSplitStar false false _).mpr ⟨h0, rfl⟩,
          (starJointRel_calSplitStar false true _).mpr ⟨h0, rfl⟩⟩
    have rel₁₁ : ∀ v, PairStarRel genSignature
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
        ((calSplit false true).starAt k₁) ((calSplit true false).starAt l₁) v ↔
        v 0 = inrTerm unitTerm ∧ v 1 = pairTerm (inrTerm unitTerm) (inlTerm unitTerm) := by
      intro v
      constructor
      · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
        obtain ⟨h0, he₁⟩ := (starJointRel_calSplitStar true true _).mp h₁
        obtain ⟨-, he₂⟩ := (starJointRel_calSplitStar true false _).mp h₂
        have he₁' : e₁ = calInj true unitTerm := he₁
        have he₂' : e₂ = calInj false unitTerm := he₂
        subst he₁' he₂'
        exact ⟨h0, hv1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨calInj true unitTerm, calInj false unitTerm, h1,
          (starJointRel_calSplitStar true true _).mpr ⟨h0, rfl⟩,
          (starJointRel_calSplitStar true false _).mpr ⟨h0, rfl⟩⟩
    let p₀₀ : {kl : (calSplit false true).Occurrence × (calSplit true false).Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          ((calSplit false true).starAt kl.1) ((calSplit true false).starAt kl.2) v} :=
      ⟨(k₀, l₀), _, (rel₀₀ (pairValues (inlTerm unitTerm)
        (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)))).mpr ⟨rfl, rfl⟩⟩
    let p₁₁ : {kl : (calSplit false true).Occurrence × (calSplit true false).Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          ((calSplit false true).starAt kl.1) ((calSplit true false).starAt kl.2) v} :=
      ⟨(k₁, l₁), _, (rel₁₁ (pairValues (inrTerm unitTerm)
        (pairTerm (inrTerm unitTerm) (inlTerm unitTerm)))).mpr ⟨rfl, rfl⟩⟩
    refine ⟨e.backward p₀₀, e.backward p₁₁,
      fun h => hk₀₁ (congrArg (fun p => p.1.1) (e.backward_injective h)), fun o => ?_, fun v => ?_,
      fun v => ?_⟩
    · have hq : ∀ q : {kl : (calSplit false true).Occurrence × (calSplit true false).Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            ((calSplit false true).starAt kl.1) ((calSplit true false).starAt kl.2) v},
          q = p₀₀ ∨ q = p₁₁ := by
        rintro ⟨⟨k, l⟩, w, hw⟩
        rcases hk k with rfl | rfl <;> rcases hl l with rfl | rfl
        · exact .inl rfl
        · exact absurd hw (not_pairStarRel_calSplit (Option.some_get k₀.property).symm
            (Option.some_get l₁.property).symm (show (0 : Nat) ≠ 1 by decide) w)
        · exact absurd hw (not_pairStarRel_calSplit (Option.some_get k₁.property).symm
            (Option.some_get l₀.property).symm (show (1 : Nat) ≠ 0 by decide) w)
        · exact .inr rfl
      rcases hq (e.forward o) with h | h
      · exact .inl (by rw [← h, e.leftInv])
      · exact .inr (by rw [← h, e.leftInv])
    · rw [(he _).1 v, e.rightInv]
      exact rel₀₀ v
    · rw [(he _).1 v, e.rightInv]
      exact rel₁₁ v
  · obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hf hg hP
    refine ⟨hPc, fun x y => ?_⟩
    rw [hPrel]
    constructor
    · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
      rcases (arrowRel_calSplit x e₁).mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (arrowRel_calSplit _ e₂).mp h₂ with ⟨-, rfl⟩ | ⟨h, -⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact absurd h inlTerm_ne_inrTerm
      · rcases (arrowRel_calSplit _ e₂).mp h₂ with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h.symm inlTerm_ne_inrTerm
        · exact .inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨_, _, rfl, (arrowRel_calSplit _ _).mpr (.inl ⟨rfl, rfl⟩),
          (arrowRel_calSplit _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨_, _, rfl, (arrowRel_calSplit _ _).mpr (.inr ⟨rfl, rfl⟩),
          (arrowRel_calSplit _ _).mpr (.inr ⟨rfl, rfl⟩)⟩

/-! ## The fixtures of the review of #519: ground splits as operands

The operands of the fixtures below are #495's ground splits (`groundSplit dom u`,
`CaseTyped.Realisation`): one star `[+i(c), −o(u c)]` for each closed guard `c` of the list `dom`,
in the list's order, R_c-shaped when the guards are distinct values (`rcShaped_groundSplit`), with
the relation `x ∈ dom` and `y ∈ ⟦u x⟧` (`arrowRel_groundSplit_iff`); and the generic identity
`Fixtures.idArrow`. Each fixture states existence, under `HMGU`, apart from its clauses about every
execution, which take none. -/

section GroundOperands

variable {κ κ₁ κ₂ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B C : CaseSort genSignature.Base} {dom dom₁ dom₂ : List (Term signature)}
  {u u₁ u₂ : Term signature → Term signature}

/-- **The relation of a ground split with closed outputs** (support; ledger S0.sequent;
`arrowRel_groundSplit_iff` with `instanceSet_value_iff`): it relates each guard `x` of `dom` to
`u x`, and nothing else. -/
theorem arrowRel_groundSplit_closed (ha : κ a = some A) (hb : κ b = some B)
    (hdom : ∀ c ∈ dom, IsValue genSignature A c ∧ IsValue genSignature B (u c))
    (x y : Term signature) :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) (groundSplit dom u) x y ↔
      x ∈ dom ∧ y = u x := by
  rw [arrowRel_groundSplit_iff ha hb (Γ := fun _ _ => none)
    fun c hc => ⟨(hdom c hc).1, InTWith.mono (fun _ _ h => h.elim) (hdom c hc).2⟩]
  exact and_congr_right fun hx => instanceSet_value_iff (hdom x hx).2

/-- **A ground split of distinct values with closed outputs is R_c-shaped** (support; ledger
S0.sequent): `rcShaped_groundSplit`, its outputs typed under the empty context. -/
theorem rcShaped_groundSplit_closed (ha : κ a = some A) (hb : κ b = some B) (hne : dom ≠ [])
    (hnd : dom.Nodup)
    (hdom : ∀ c ∈ dom, IsValue genSignature A c ∧ IsValue genSignature B (u c)) :
    RcShaped κ (arrowPlacement a b) (groundSplit dom u) :=
  rcShaped_groundSplit ha hb (Γ := fun _ _ => none) hne hnd
    fun c hc => ⟨(hdom c hc).1, InTWith.mono (fun _ _ h => h.elim) (hdom c hc).2⟩

/-- **The joint relation of a pair of stars of two ground splits with closed outputs** (support;
ledger S0.sequent): the star `k` of the first and the star `l` of the second are compatible exactly
when their guards are one value `x`, and then their joint relation relates `x` to
`pair(u₁ x, u₂ x)` only. So the compatible keys are read off the two lists, whatever their orders.
-/
theorem pairStarRel_groundSplit_iff (ha₁ : κ₁ a = some A) (hb₁ : κ₁ b = some B)
    (ha₂ : κ₂ a = some A) (hb₂ : κ₂ b = some C)
    (hdom₁ : ∀ c ∈ dom₁, IsValue genSignature A c ∧ IsValue genSignature B (u₁ c))
    (hdom₂ : ∀ c ∈ dom₂, IsValue genSignature A c ∧ IsValue genSignature C (u₂ c))
    {k l : Nat} {s₁ s₂ : RawStar signature} (hs₁ : groundSplit dom₁ u₁ k = some s₁)
    (hs₂ : groundSplit dom₂ u₂ l = some s₂) (v : Nat → Term signature) :
    PairStarRel genSignature (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) s₁ s₂ v ↔
      dom₁[k]? = some (v 0) ∧ dom₂[l]? = some (v 0) ∧
        v 1 = pairTerm (u₁ (v 0)) (u₂ (v 0)) := by
  have hg₁ : ∀ c ∈ dom₁, Term.Ground c := fun c hc => ground_of_isValue (hdom₁ c hc).1
  have hg₂ : ∀ c ∈ dom₂, Term.Ground c := fun c hc => ground_of_isValue (hdom₂ c hc).1
  constructor
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    obtain ⟨hk, hr₁⟩ := (starJointRel_groundSplit_iff hg₁ hs₁ _ _).mp h₁
    obtain ⟨hl, hr₂⟩ := (starJointRel_groundSplit_iff hg₂ hs₂ _ _).mp h₂
    obtain ⟨-, rfl⟩ := (arrowRel_groundSplit_closed ha₁ hb₁ hdom₁ _ _).mp hr₁
    obtain ⟨-, rfl⟩ := (arrowRel_groundSplit_closed ha₂ hb₂ hdom₂ _ _).mp hr₂
    exact ⟨hk, hl, hv1⟩
  · rintro ⟨hk, hl, hv1⟩
    exact ⟨_, _, hv1,
      (starJointRel_groundSplit_iff hg₁ hs₁ _ _).mpr
        ⟨hk, (arrowRel_groundSplit_closed ha₁ hb₁ hdom₁ _ _).mpr ⟨List.mem_of_getElem? hk, rfl⟩⟩,
      (starJointRel_groundSplit_iff hg₂ hs₂ _ _).mpr
        ⟨hl, (arrowRel_groundSplit_closed ha₂ hb₂ hdom₂ _ _).mpr ⟨List.mem_of_getElem? hl, rfl⟩⟩⟩

end GroundOperands

/-! ### No compatible pair: partial factors with disjoint guard domains -/

/-- **The one-branch split `[+i(inl ⋆), −o(⋆)]`** at `2 → 1` (calibration; ledger G1.comp): #495's
ground split of the one guard `inl ⋆`. Non-empty, R_c-shaped and partial: no star at `inr ⋆`. The
arrow of #492's `calPartialArrow` (`CaseTyped.DeterminacyCalibration`), written as a ground split,
as its partner `calInrBranch` is, so that the ground splits' lemmas read both factors
(`pairStarRel_groundSplit_iff`). -/
def calInlBranch : RawConstellation signature := groundSplit [inlTerm unitTerm] fun _ => unitTerm

/-- **The one-branch split `[+i(inr ⋆), −o(⋆)]`** at `2 → 1` (calibration; ledger G1.comp): the
ground split of the one guard `inr ⋆`. Non-empty, R_c-shaped and partial: no star at `inl ⋆`. -/
def calInrBranch : RawConstellation signature := groundSplit [inrTerm unitTerm] fun _ => unitTerm

/-- **No compatible pair: the pairing of two non-empty partial R_c-shaped factors with disjoint
guard domains has no occurrence** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #519, item 6: "nonempty partial shaped factors with disjoint guard domains
giving zero pairing occurrences … not a member or CaseArrow, no claim of empty source formation"),
with `f = [+i(inl ⋆), −o(⋆)]` and `g = [+i(inr ⋆), −o(⋆)]` at `2 → 1`.
- *The factors*: each is R_c-shaped, with a star, and not a member of `⊢ 2^⊥, 1`, its guard
  missing a value of `2` (IC6 on R_c-shaped arrows).
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`pairing_exists_execution`, which asks R_c-shaped factors with a star each, not members).
- *One occurrence of every `f × g`*, with no `HMGU` (`prodOf_bijection`): the one pair of stars,
  which the joint refinement matches although the two guards meet at no value, the projections'
  guards `pair(inl ⋆, y)` and `pair(x, inr ⋆)` unifying.
- *No occurrence of any pairing execution*, for every `f × g`: the pair is not compatible, `inl ⋆`
  and `inr ⋆` being distinct (`pairing_bijection`, `pairStarRel_groundSplit_iff`), and the diagonal
  cut keeps the compatible pairs only. So no pairing execution is a member of `⊢ 2^⊥, 1 × 1`, a
  member having a star (D1-a, `rcShaped_of_arrowSequent`), nor a case-defined arrow.
Nothing is claimed about an empty source type: the source is `2`, and the pairing is the empty
constellation there, which is no arrow. -/
theorem calPairing_disjointDomains :
    (RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calInlBranch ∧
        (∃ k, Occurs calInlBranch k) ∧
        ¬ arrowSequent (arrowTyping Fixtures.two .one) 0 1 calInlBranch) ∧
      (RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calInrBranch ∧
        (∃ k, Occurs calInrBranch k) ∧
        ¬ arrowSequent (arrowTyping Fixtures.two .one) 0 1 calInrBranch) ∧
      (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) calInlBranch calInrBranch F) ∧
        ∃ P, PairingExecution 0 calInlBranch calInrBranch P) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
          calInlBranch calInrBranch F → ∃ c : F.Occurrence, ∀ c', c' = c) ∧
      ∀ P, PairingExecution 0 calInlBranch calInrBranch P →
        (∀ k, ¬ Occurs P k) ∧
          ¬ arrowSequent (arrowTyping Fixtures.two (.prod .one .one)) 0 1 P ∧
          ¬ CaseArrow (arrowTyping Fixtures.two (.prod .one .one)) 0 1 P := by
  have h0 : arrowTyping Fixtures.two .one 0 = some Fixtures.two := rfl
  have h1 : arrowTyping Fixtures.two .one 1 = some (.one : CaseSort genSignature.Base) := rfl
  have hdl : ∀ c ∈ [inlTerm unitTerm], IsValue genSignature Fixtures.two c ∧
      IsValue genSignature .one ((fun _ => unitTerm) c) := fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact ⟨.inl .unit, .unit⟩
  have hdr : ∀ c ∈ [inrTerm unitTerm], IsValue genSignature Fixtures.two c ∧
      IsValue genSignature .one ((fun _ => unitTerm) c) := fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact ⟨.inr .unit, .unit⟩
  have hfs : RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calInlBranch :=
    rcShaped_groundSplit_closed h0 h1 (List.cons_ne_nil _ _) (List.pairwise_singleton _ _) hdl
  have hgs : RcShaped (arrowTyping Fixtures.two .one) (arrowPlacement 0 1) calInrBranch :=
    rcShaped_groundSplit_closed h0 h1 (List.cons_ne_nil _ _) (List.pairwise_singleton _ _) hdr
  have hfne : ∃ k, Occurs calInlBranch k := ⟨0, rfl⟩
  have hgne : ∃ k, Occurs calInrBranch k := ⟨0, rfl⟩
  have hfnm : ¬ arrowSequent (arrowTyping Fixtures.two .one) 0 1 calInlBranch := fun hm => by
    obtain ⟨d, hd⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped h0 h1 hfs)).mp
      ((arrowSequent_iff_exhaustiveAt h0 h1 hfs).mp hm) (inrTerm unitTerm) (.inr .unit)
    exact inlTerm_ne_inrTerm
      (List.mem_singleton.mp ((arrowRel_groundSplit_closed h0 h1 hdl _ _).mp hd).1).symm
  have hgnm : ¬ arrowSequent (arrowTyping Fixtures.two .one) 0 1 calInrBranch := fun hm => by
    obtain ⟨d, hd⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped h0 h1 hgs)).mp
      ((arrowSequent_iff_exhaustiveAt h0 h1 hgs).mp hm) (inlTerm unitTerm) (.inl .unit)
    exact inlTerm_ne_inrTerm
      (List.mem_singleton.mp ((arrowRel_groundSplit_closed h0 h1 hdr _ _).mp hd).1)
  refine ⟨⟨hfs, hfne, hfnm⟩, ⟨hgs, hgne, hgnm⟩, fun hMGU => ?_, fun F hF => ?_, fun P hP => ?_⟩
  · obtain ⟨hF, -, hP⟩ := pairing_exists_execution hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hfs hfne h0 h1 hgs hgne
    exact ⟨hF, hP⟩
  · obtain ⟨e, -⟩ := prodOf_bijection SortOracle.gen SortCode.gen sortInhabited_gen h0 h1 hfs
      hfne h0 h1 hgs hgne hF
    have hk : ∀ k : calInlBranch.Occurrence, k = ⟨0, rfl⟩ := fun k =>
      Subtype.ext (Nat.lt_one_iff.mp (occurs_groundSplit.mp k.property))
    have hl : ∀ l : calInrBranch.Occurrence, l = ⟨0, rfl⟩ := fun l =>
      Subtype.ext (Nat.lt_one_iff.mp (occurs_groundSplit.mp l.property))
    refine ⟨e.backward (⟨0, rfl⟩, ⟨0, rfl⟩), fun c' => ?_⟩
    rw [← e.leftInv c']
    exact congrArg e.backward (Prod.ext (hk _) (hl _))
  · obtain ⟨F, hF, hE⟩ := hP
    have hno : ∀ k, ¬ Occurs P k := fun k hk => by
      obtain ⟨e, -⟩ := pairing_bijection SortOracle.gen SortCode.gen sortInhabited_gen h0 h1 hfs
        hfne h0 h1 hgs hgne (κ := arrowTyping Fixtures.two (.prod .one .one)) rfl rfl hF hE
      obtain ⟨v, hv⟩ := (e.forward ⟨k, hk⟩).2
      obtain ⟨hk', hl', -⟩ := (pairStarRel_groundSplit_iff h0 h1 h0 h1 hdl hdr
        (Option.some_get (e.forward ⟨k, hk⟩).1.1.property).symm
        (Option.some_get (e.forward ⟨k, hk⟩).1.2.property).symm v).mp hv
      exact inlTerm_ne_inrTerm ((List.mem_singleton.mp (List.mem_of_getElem? hk')).symm.trans
        (List.mem_singleton.mp (List.mem_of_getElem? hl')))
    refine ⟨hno, fun hm => ?_, fun hc => ?_⟩
    · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped
        (rcShaped_of_arrowSequent (κ := arrowTyping Fixtures.two (.prod .one .one)) rfl rfl hm)
      exact hno k hk
    · obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hc.1.toRcShaped
      exact hno k hk

/-! ### Outputs of different sorts, and one generic branch against two split branches -/

/-- **The tuples of the identity's star** (support; ledger S0.sequent): `[+i(x), −o(x)]` relates
each value of `A` to itself, and nothing else (`arrowRel_identity`, the identity having one star).
-/
theorem starJointRel_idArrow {A : CaseSort genSignature.Base} {k : Nat} {s : RawStar signature}
    (hs : Fixtures.idArrow k = some s) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation (arrowTyping A A) 0 1) (rootSite 0) [rootSite 1] s
        (pairValues x y) ↔ x = y ∧ IsValue genSignature A x := by
  have hshape : ArrowShape (rootSite 0) (rootSite 1) Fixtures.idArrow :=
    arrowShape_of_rcShaped (κ := arrowTyping A A) (a := 0) (b := 1) rfl rfl
      (units_arrowTyping idArrow_eq_listStar A).1.1.toRcShaped
  rw [← arrowRel_identity idArrow_eq_listStar A x y]
  constructor
  · intro h
    exact (jointRel_singleton_iff hshape (pairValues x y)).mp ⟨k, s, hs, h⟩
  · intro h
    obtain ⟨k', s', hs', h'⟩ := (jointRel_singleton_iff hshape (pairValues x y)).mpr h
    obtain ⟨-, rfl⟩ := idArrow_apply hs
    obtain ⟨-, rfl⟩ := idArrow_apply hs'
    exact h'

/-- **Outputs of different sorts, and one generic branch against two split branches: the pairing
`⟨id_2, !_2⟩ : 2 → 2 × 1`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #519, item 6: "Add a heterogeneous-output fixture (B ≠ C) and unequal splits
(e.g. one generic branch and two split branches …)"), with `f = [+i(x), −o(x)]`, the generic
identity `Fixtures.idArrow`, one star, and `g = [+i(inl ⋆), −o(⋆)] ⊎ [+i(inr ⋆), −o(⋆)]`, HD3e's
`calCollapseSplit` (`CaseTyped.ProvenanceCalibration`), a case-defined arrow `2 → 1`
(`calCollapseSplit_caseArrow`) with two stars, at the closed guards `inl ⋆` and `inr ⋆`. The two
outputs have the sorts `2` and `1`, which differ, and the two splits differ: one generic guard
against two closed ones.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`exists_pairingExecution`).
- *Two occurrences of every `f × g`*, with no `HMGU` (`prodOf_bijection`): the one star of `f`
  with each star of `g`.
- *Every pairing execution*, for every `f × g`: a case-defined arrow `2 → 2 × 1` relating each
  value `x` of `2` to `pair(x, ⋆)` and nothing else (`pairing_caseArrow_arrowTyping`), with exactly
  two occurrences, both pairs being compatible: the generic star of `f` is used twice, once at each
  guard of `g` (`pairing_bijection`). -/
theorem calPairing_heterogeneous :
    Fixtures.two ≠ (CaseSort.one : CaseSort genSignature.Base) ∧
      (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) Fixtures.idArrow calCollapseSplit F) ∧
        ∃ P, PairingExecution 0 Fixtures.idArrow calCollapseSplit P) ∧
      (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
          Fixtures.idArrow calCollapseSplit F →
        ∃ c₀ c₁ : F.Occurrence, c₀ ≠ c₁ ∧ ∀ c, c = c₀ ∨ c = c₁) ∧
      ∀ P, PairingExecution 0 Fixtures.idArrow calCollapseSplit P →
        CaseArrow (arrowTyping Fixtures.two (.prod Fixtures.two .one)) 0 1 P ∧
          (∀ x y, ArrowRel genSignature
              (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two .one)) 0 1) (rootSite 0)
              (rootSite 1) P x y ↔
            IsValue genSignature Fixtures.two x ∧ y = pairTerm x unitTerm) ∧
          ∃ o₀ o₁ : P.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁ := by
  have hf : CaseArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 Fixtures.idArrow :=
    (units_arrowTyping idArrow_eq_listStar Fixtures.two).1
  have hg' : CaseArrow (arrowTyping Fixtures.two .one) 0 1 calCollapseSplit :=
    calCollapseSplit_caseArrow rfl rfl
  have hgrel : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping Fixtures.two .one) 0 1)
      (rootSite 0) (rootSite 1) calCollapseSplit x y ↔
      IsValue genSignature Fixtures.two x ∧ y = unitTerm := fun _ _ =>
    calCollapseSplit_arrowRel rfl rfl
  -- the stars of the two operands
  let k₀ : Fixtures.idArrow.Occurrence := ⟨0, rfl⟩
  let l₀ : calCollapseSplit.Occurrence := ⟨0, rfl⟩
  let l₁ : calCollapseSplit.Occurrence := ⟨1, rfl⟩
  have hk : ∀ k : Fixtures.idArrow.Occurrence, k = k₀ := fun k =>
    Subtype.ext (idArrow_apply (Option.some_get k.property).symm).1
  have hl : ∀ l : calCollapseSplit.Occurrence, l = l₀ ∨ l = l₁ := fun l => by
    have hlt : l.val < 2 := occurs_groundSplit.mp l.property
    have hcases : l.val = 0 ∨ l.val = 1 := by omega
    rcases hcases with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hl₀₁ : l₀ ≠ l₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  refine ⟨fun h => (by cases h), fun hMGU => ?_, fun F hF => ?_, fun P hP => ?_⟩
  · obtain ⟨hF, -, hP⟩ := exists_pairingExecution hMGU hf hg'
    exact ⟨hF, hP⟩
  · obtain ⟨e, -⟩ := prodOf_bijection SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
      hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg'.1.toRcShaped
      (exists_occurs_of_rcShaped hg'.1.toRcShaped) hF
    refine ⟨e.backward (k₀, l₀), e.backward (k₀, l₁),
      fun h => hl₀₁ (congrArg Prod.snd (e.backward_injective h)), fun c => ?_⟩
    rcases hl (e.forward c).2 with h₂ | h₂
    · exact .inl (by rw [← e.leftInv c]; exact congrArg e.backward (Prod.ext (hk _) h₂))
    · exact .inr (by rw [← e.leftInv c]; exact congrArg e.backward (Prod.ext (hk _) h₂))
  · obtain ⟨hPc, hPrel⟩ := pairing_caseArrow_arrowTyping hf hg' hP
    refine ⟨hPc, fun x y => ?_, ?_⟩
    · rw [hPrel]
      constructor
      · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
        obtain ⟨rfl, hx⟩ := (arrowRel_identity idArrow_eq_listStar Fixtures.two x e₁).mp h₁
        obtain ⟨-, rfl⟩ := (hgrel x e₂).mp h₂
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨x, unitTerm, rfl, (arrowRel_identity idArrow_eq_listStar Fixtures.two x x).mpr
          ⟨rfl, hx⟩, (hgrel x unitTerm).mpr ⟨hx, rfl⟩⟩
    · obtain ⟨F, hF, hE⟩ := hP
      obtain ⟨e, -⟩ := pairing_bijection SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
        hf.1.toRcShaped (exists_occurs_of_rcShaped hf.1.toRcShaped) rfl rfl hg'.1.toRcShaped
        (exists_occurs_of_rcShaped hg'.1.toRcShaped)
        (κ := arrowTyping Fixtures.two (.prod Fixtures.two .one)) rfl rfl hF hE
      -- both pairs are compatible: the generic star meets each closed guard
      have hcompat : ∀ (l : calCollapseSplit.Occurrence) (c : Term signature),
          (genValues Fixtures.two)[l.val]? = some c →
          PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (Fixtures.idArrow.starAt k₀)
            (calCollapseSplit.starAt l) (pairValues c (pairTerm c unitTerm)) := fun l c hc =>
        ⟨c, unitTerm, rfl,
          (starJointRel_idArrow (Option.some_get k₀.property).symm c c).mpr
            ⟨rfl, mem_genValues_iff.mp (List.mem_of_getElem? hc)⟩,
          (starJointRel_groundSplit_iff
            (fun c hc => ground_of_isValue (mem_genValues_iff.mp hc))
            (Option.some_get l.property).symm c unitTerm).mpr
            ⟨hc, (hgrel c unitTerm).mpr ⟨mem_genValues_iff.mp (List.mem_of_getElem? hc), rfl⟩⟩⟩
      let p₀ : {kl : Fixtures.idArrow.Occurrence × calCollapseSplit.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (Fixtures.idArrow.starAt kl.1)
            (calCollapseSplit.starAt kl.2) v} := ⟨(k₀, l₀), _, hcompat l₀ (inlTerm unitTerm) rfl⟩
      let p₁ : {kl : Fixtures.idArrow.Occurrence × calCollapseSplit.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two .one) 0 1) (Fixtures.idArrow.starAt kl.1)
            (calCollapseSplit.starAt kl.2) v} := ⟨(k₀, l₁), _, hcompat l₁ (inrTerm unitTerm) rfl⟩
      refine ⟨e.backward p₀, e.backward p₁,
        fun h => hl₀₁ (congrArg (fun p => p.1.2) (e.backward_injective h)), fun o => ?_⟩
      have hq : e.forward o = p₀ ∨ e.forward o = p₁ := by
        rcases hl (e.forward o).1.2 with h₂ | h₂
        · exact .inl (Subtype.ext (Prod.ext (hk _) h₂))
        · exact .inr (Subtype.ext (Prod.ext (hk _) h₂))
      rcases hq with h | h
      · exact .inl (by rw [← h, e.leftInv])
      · exact .inr (by rw [← h, e.leftInv])

/-! ### Swapped indices: the compatible keys are off the diagonal -/

/-- **The identity of `2`, split by ground cases in the order `inr ⋆`, `inl ⋆`** (calibration;
ledger G1.comp): #495's ground split `[+i(inr ⋆), −o(inr ⋆)] ⊎ [+i(inl ⋆), −o(inl ⋆)]`, the stars
of `calEtaTwo` (`CaseTyped.CompositionCalibration`) in the other order. -/
def calEtaTwoSwapped : RawConstellation signature :=
  groundSplit [inrTerm unitTerm, inlTerm unitTerm] fun c => c

/-- **Swapped indices: the compatible keys are off the diagonal** (calibration; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #519, item 6: "unequal splits (e.g. … or
swapped occurrence indices so compatible keys are off-diagonal)"), with `f = calEtaTwo`, the
identity of `2` split in the order `inl ⋆`, `inr ⋆`, and `g = calEtaTwoSwapped`, the same split in
the order `inr ⋆`, `inl ⋆`: two R_c-shaped arrows `2 → 2` whose stars with one guard have
different indices.
- *Existence*, with principal unifiers: an `f × g` and a pairing execution
  (`pairing_exists_execution`).
- *The compatible pairs of stars are `(0, 1)` and `(1, 0)`*: a star of `f` and a star of `g` have
  a common tuple exactly when their indices differ (`pairStarRel_groundSplit_iff`). The diagonal
  pairs `(0, 0)` and `(1, 1)`, whose guards are `inl ⋆` against `inr ⋆`, are not compatible.
- *Four occurrences of every `f × g`*, with no `HMGU`, the diagonal pairs included
  (`prodOf_bijection`).
- *Two occurrences of every execution of the cut of `Diag_2` against every `f × g`*: the
  correspondence of `pairing_bijection`, each occurrence's relation its pair's joint relation,
  sends one to the pair `(0, 1)`, relating `inl ⋆` to `pair(inl ⋆, inl ⋆)` only, and the other to
  the pair `(1, 0)`, relating `inr ⋆` to `pair(inr ⋆, inr ⋆)` only. No occurrence has a diagonal
  key: the correspondence follows the guards, not the indices. -/
theorem calPairing_swappedIndices :
    (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
        (rootSite 1) calEtaTwo calEtaTwoSwapped F) ∧
      ∃ P, PairingExecution 0 calEtaTwo calEtaTwoSwapped P) ∧
    (∀ kl : calEtaTwo.Occurrence × calEtaTwoSwapped.Occurrence,
      (∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt kl.1)
          (calEtaTwoSwapped.starAt kl.2) v) ↔
        (kl.1.val = 0 ∧ kl.2.val = 1) ∨ (kl.1.val = 1 ∧ kl.2.val = 0)) ∧
    (∀ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        calEtaTwo calEtaTwoSwapped F →
      ∃ c₀₀ c₀₁ c₁₀ c₁₁ : F.Occurrence, (c₀₀ ≠ c₀₁ ∧ c₀₀ ≠ c₁₀ ∧ c₀₀ ≠ c₁₁ ∧ c₀₁ ≠ c₁₀ ∧
        c₀₁ ≠ c₁₁ ∧ c₁₀ ≠ c₁₁) ∧ ∀ c, c = c₀₀ ∨ c = c₀₁ ∨ c = c₁₀ ∨ c = c₁₁) ∧
    ∀ F P, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        calEtaTwo calEtaTwoSwapped F →
      WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F P →
      ∃ e : IndexBijection P.Occurrence {kl : calEtaTwo.Occurrence × calEtaTwoSwapped.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt kl.1)
            (calEtaTwoSwapped.starAt kl.2) v},
        (∀ o v, StarJointRel genSignature
            (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
            (rootSite 0) [rootSite 1] (P.starAt o) v ↔
          PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (calEtaTwo.starAt (e.forward o).1.1) (calEtaTwoSwapped.starAt (e.forward o).1.2) v) ∧
        ∃ o₀₁ o₁₀ : P.Occurrence, o₀₁ ≠ o₁₀ ∧ (∀ o, o = o₀₁ ∨ o = o₁₀) ∧
          ((e.forward o₀₁).1.1.val = 0 ∧ (e.forward o₀₁).1.2.val = 1) ∧
          ((e.forward o₁₀).1.1.val = 1 ∧ (e.forward o₁₀).1.2.val = 0) ∧
          (∀ v, StarJointRel genSignature
              (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
              (rootSite 0) [rootSite 1] (P.starAt o₀₁) v ↔
            v 0 = inlTerm unitTerm ∧ v 1 = pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) ∧
          ∀ v, StarJointRel genSignature
              (arrowLocation (arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) 0 1)
              (rootSite 0) [rootSite 1] (P.starAt o₁₀) v ↔
            v 0 = inrTerm unitTerm ∧ v 1 = pairTerm (inrTerm unitTerm) (inrTerm unitTerm) := by
  have h0 : arrowTyping Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have h1 : arrowTyping Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  have hd₁ : ∀ c ∈ genValues Fixtures.two, IsValue genSignature Fixtures.two c ∧
      IsValue genSignature Fixtures.two ((fun c => c) c) := fun c hc =>
    ⟨mem_genValues_iff.mp hc, mem_genValues_iff.mp hc⟩
  have hd₂ : ∀ c ∈ [inrTerm unitTerm, inlTerm unitTerm], IsValue genSignature Fixtures.two c ∧
      IsValue genSignature Fixtures.two ((fun c => c) c) := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨.inr .unit, .inr .unit⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨.inl .unit, .inl .unit⟩
  have hfs : RcShaped (arrowTyping Fixtures.two Fixtures.two) (arrowPlacement 0 1) calEtaTwo :=
    rcShaped_groundSplit_closed h0 h1 (List.cons_ne_nil _ _) (genValues_nodup _) hd₁
  have hgs : RcShaped (arrowTyping Fixtures.two Fixtures.two) (arrowPlacement 0 1)
      calEtaTwoSwapped :=
    rcShaped_groundSplit_closed h0 h1 (List.cons_ne_nil _ _)
      (List.pairwise_cons.mpr ⟨fun c hc => by
        rw [List.mem_singleton.mp hc]
        exact fun h => inlTerm_ne_inrTerm h.symm, List.pairwise_singleton _ _⟩) hd₂
  have hfne : ∃ k, Occurs calEtaTwo k := ⟨0, rfl⟩
  have hgne : ∃ k, Occurs calEtaTwoSwapped k := ⟨0, rfl⟩
  -- the two stars of each split
  let k₀ : calEtaTwo.Occurrence := ⟨0, rfl⟩
  let k₁ : calEtaTwo.Occurrence := ⟨1, rfl⟩
  let l₀ : calEtaTwoSwapped.Occurrence := ⟨0, rfl⟩
  let l₁ : calEtaTwoSwapped.Occurrence := ⟨1, rfl⟩
  have hk : ∀ k : calEtaTwo.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    have hlt : k.val < 2 := occurs_groundSplit.mp k.property
    have hcases : k.val = 0 ∨ k.val = 1 := by omega
    rcases hcases with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hl : ∀ l : calEtaTwoSwapped.Occurrence, l = l₀ ∨ l = l₁ := fun l => by
    have hlt : l.val < 2 := occurs_groundSplit.mp l.property
    have hcases : l.val = 0 ∨ l.val = 1 := by omega
    rcases hcases with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  have hl₀₁ : l₀ ≠ l₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  -- the joint relation of a pair of stars, read off the two lists
  have hpair : ∀ (k : calEtaTwo.Occurrence) (l : calEtaTwoSwapped.Occurrence)
      (v : Nat → Term signature),
      PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt k)
          (calEtaTwoSwapped.starAt l) v ↔
        (genValues Fixtures.two)[k.val]? = some (v 0) ∧
          [inrTerm unitTerm, inlTerm unitTerm][l.val]? = some (v 0) ∧
          v 1 = pairTerm (v 0) (v 0) := fun k l v =>
    pairStarRel_groundSplit_iff h0 h1 h0 h1 hd₁ hd₂ (Option.some_get k.property).symm
      (Option.some_get l.property).symm v
  have rel₀₁ : ∀ v, PairStarRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt k₀)
      (calEtaTwoSwapped.starAt l₁) v ↔
      v 0 = inlTerm unitTerm ∧ v 1 = pairTerm (inlTerm unitTerm) (inlTerm unitTerm) := fun v => by
    rw [hpair]
    constructor
    · rintro ⟨h, -, h1'⟩
      have h0' : inlTerm unitTerm = v 0 := Option.some.inj h
      rw [← h0'] at h1'
      exact ⟨h0'.symm, h1'⟩
    · rintro ⟨h0', h1'⟩
      rw [h0', h1']
      exact ⟨rfl, rfl, rfl⟩
  have rel₁₀ : ∀ v, PairStarRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt k₁)
      (calEtaTwoSwapped.starAt l₀) v ↔
      v 0 = inrTerm unitTerm ∧ v 1 = pairTerm (inrTerm unitTerm) (inrTerm unitTerm) := fun v => by
    rw [hpair]
    constructor
    · rintro ⟨h, -, h1'⟩
      have h0' : inrTerm unitTerm = v 0 := Option.some.inj h
      rw [← h0'] at h1'
      exact ⟨h0'.symm, h1'⟩
    · rintro ⟨h0', h1'⟩
      rw [h0', h1']
      exact ⟨rfl, rfl, rfl⟩
  have not₀₀ : ∀ v, ¬ PairStarRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt k₀)
      (calEtaTwoSwapped.starAt l₀) v := fun v h => by
    obtain ⟨h₁, h₂, -⟩ := (hpair k₀ l₀ v).mp h
    exact inlTerm_ne_inrTerm ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
  have not₁₁ : ∀ v, ¬ PairStarRel genSignature
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
      (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt k₁)
      (calEtaTwoSwapped.starAt l₁) v := fun v h => by
    obtain ⟨h₁, h₂, -⟩ := (hpair k₁ l₁ v).mp h
    exact inlTerm_ne_inrTerm ((Option.some.inj h₂).trans (Option.some.inj h₁).symm)
  have hc₀₁ := (rel₀₁ (pairValues (inlTerm unitTerm)
    (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)))).mpr ⟨rfl, rfl⟩
  have hc₁₀ := (rel₁₀ (pairValues (inrTerm unitTerm)
    (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)))).mpr ⟨rfl, rfl⟩
  refine ⟨fun hMGU => ?_, fun kl => ?_, fun F hF => ?_, fun F P hF hE => ?_⟩
  · obtain ⟨hF, -, hP⟩ := pairing_exists_execution hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hfs hfne h0 h1 hgs hgne
    exact ⟨hF, hP⟩
  · obtain ⟨k, l⟩ := kl
    rcases hk k with rfl | rfl <;> rcases hl l with rfl | rfl
    · exact ⟨fun ⟨v, hv⟩ => absurd hv (not₀₀ v), fun h => by
        rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)⟩
    · exact ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => ⟨_, hc₀₁⟩⟩
    · exact ⟨fun _ => .inr ⟨rfl, rfl⟩, fun _ => ⟨_, hc₁₀⟩⟩
    · exact ⟨fun ⟨v, hv⟩ => absurd hv (not₁₁ v), fun h => by
        rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)⟩
  · obtain ⟨e, -⟩ := prodOf_bijection SortOracle.gen SortCode.gen sortInhabited_gen h0 h1 hfs
      hfne h0 h1 hgs hgne hF
    have hback : ∀ c k l, e.forward c = (k, l) → c = e.backward (k, l) := fun c k l h => by
      rw [← h, e.leftInv]
    refine ⟨e.backward (k₀, l₀), e.backward (k₀, l₁), e.backward (k₁, l₀), e.backward (k₁, l₁),
      ⟨fun h => hl₀₁ (congrArg Prod.snd (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
        fun h => hl₀₁ (congrArg Prod.snd (e.backward_injective h))⟩, fun c => ?_⟩
    rcases hk (e.forward c).1 with h₁ | h₁ <;> rcases hl (e.forward c).2 with h₂ | h₂
    · exact .inl (hback c _ _ (Prod.ext h₁ h₂))
    · exact .inr (.inl (hback c _ _ (Prod.ext h₁ h₂)))
    · exact .inr (.inr (.inl (hback c _ _ (Prod.ext h₁ h₂))))
    · exact .inr (.inr (.inr (hback c _ _ (Prod.ext h₁ h₂))))
  · obtain ⟨e, he⟩ := pairing_bijection SortOracle.gen SortCode.gen sortInhabited_gen h0 h1 hfs
      hfne h0 h1 hgs hgne (κ := arrowTyping Fixtures.two (.prod Fixtures.two Fixtures.two)) rfl
      rfl hF hE
    let p₀₁ : {kl : calEtaTwo.Occurrence × calEtaTwoSwapped.Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt kl.1)
          (calEtaTwoSwapped.starAt kl.2) v} := ⟨(k₀, l₁), _, hc₀₁⟩
    let p₁₀ : {kl : calEtaTwo.Occurrence × calEtaTwoSwapped.Occurrence //
        ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
          (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt kl.1)
          (calEtaTwoSwapped.starAt kl.2) v} := ⟨(k₁, l₀), _, hc₁₀⟩
    refine ⟨e, fun o v => (he o).1 v, e.backward p₀₁, e.backward p₁₀,
      fun h => hk₀₁ (congrArg (fun p => p.1.1) (e.backward_injective h)), fun o => ?_, ?_, ?_,
      fun v => ?_, fun v => ?_⟩
    · have hq : ∀ q : {kl : calEtaTwo.Occurrence × calEtaTwoSwapped.Occurrence //
          ∃ v, PairStarRel genSignature (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1)
            (arrowLocation (arrowTyping Fixtures.two Fixtures.two) 0 1) (calEtaTwo.starAt kl.1)
            (calEtaTwoSwapped.starAt kl.2) v}, q = p₀₁ ∨ q = p₁₀ := by
        rintro ⟨⟨k, l⟩, w, hw⟩
        rcases hk k with rfl | rfl <;> rcases hl l with rfl | rfl
        · exact absurd hw (not₀₀ w)
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hw (not₁₁ w)
      rcases hq (e.forward o) with h | h
      · exact .inl (by rw [← h, e.leftInv])
      · exact .inr (by rw [← h, e.leftInv])
    · rw [e.rightInv]
      exact ⟨rfl, rfl⟩
    · rw [e.rightInv]
      exact ⟨rfl, rfl⟩
    · rw [(he _).1 v, e.rightInv]
      exact rel₀₁ v
    · rw [(he _).1 v, e.rightInv]
      exact rel₁₀ v

/-! ### η fails outside functions: a fresh output shared by the two components -/

section SharedOutput

variable {τ : CaseSort genSignature.Base}

/-- **The instances of `pair(x, x)`, `x : τ`, are the diagonal of `τ × τ`** (support; ledger
S0.pres), under the context `x : τ`: the shared variable takes one value in both components. -/
theorem instanceSet_pairXX_iff (y : Term signature) :
    InstanceSet genSignature (diagCtx τ) (pairTerm X X) y ↔
      ∃ b, IsValue genSignature τ b ∧ y = pairTerm b b := by
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ 0, hθ 0 τ rfl, subst_pairTerm θ X X⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun _ => b, fun x s hx => ?_, subst_pairTerm _ X X⟩
    by_cases hx0 : x = 0
    · rw [hx0] at hx
      cases hx
      exact hb
    · simp [diagCtx, hx0] at hx

end SharedOutput

/-- **The one-star arrow `[+i(⋆), −o(pair(x, x))]`** at `1 → 2 × 2` (calibration; ledger G1.comp;
the review of #519, item 6: "the single fresh output pair with shared variable"): #495's ground
split of the one value of `1`, whose output is a pair with one fresh variable in both components.
An R_c-shaped member whose relation is the diagonal; not a function. -/
def calSharedPair : RawConstellation signature := groundSplit [unitTerm] fun _ => pairTerm X X

/-- **Every composite of an R_c-shaped arrow with one star and a projection, by execution**
(support; ledger S0.exec): for an R_c-shaped `f : A → B × C` with one star, whatever its relation,
with principal unifiers a composite with `π_j` exists, and every composite is R_c-shaped, with a
star, and has the relation `R_{π_j} ∘ R_f`. #503's Lemma A for per-star arrows
(`composite_perStarArrows`), read at the fixed typing: the composite's occurrences are keyed
injectively by pairs of a star of `f` and the star of `π_j`, so it has one star at most, and its
guards are disjoint; `R_f` need not be functional. -/
theorem composite_oneStar_projArrow {A B C : CaseSort genSignature.Base}
    {f : RawConstellation signature} (j : Bool)
    (hf : RcShaped (arrowTyping A (.prod B C)) (arrowPlacement 0 1) f)
    (hone : ∀ k, Occurs f k → k = 0) :
    (HMGU → ∃ E, CompositeExecution 1 f (projArrow j) E) ∧
      ∀ E, CompositeExecution 1 f (projArrow j) E →
        RcShaped (arrowTyping A (projSort j B C)) (arrowPlacement 0 1) E ∧ (∃ k, Occurs E k) ∧
          ∀ x z, ArrowRel genSignature (arrowLocation (arrowTyping A (projSort j B C)) 0 1)
              (rootSite 0) (rootSite 1) E x z ↔
            ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1) (rootSite 0)
                (rootSite 1) f x y ∧
              ArrowRel genSignature
                (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1) (rootSite 0)
                (rootSite 1) (projArrow j) y z := by
  let κ : Nat → Option (CaseSort genSignature.Base) := fun n => [A, .prod B C, projSort j B C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some (.prod B C) := rfl
  have h2 : κ 2 = some (projSort j B C) := rfl
  have hfne := exists_occurs_of_rcShaped hf
  have hf' : RcShaped κ (arrowPlacement 0 1) f :=
    (rcShaped_arrow_congr (κ := κ) (a := 0) (b := 1) (κ' := arrowTyping A (.prod B C)) (a' := 0)
      (b' := 1) rfl rfl).mpr hf
  have hπ' : RcShaped κ (arrowPlacement 1 2) (projArrow j) :=
    (rcShaped_arrow_congr (κ := κ) (a := 1) (b := 2)
      (κ' := arrowTyping (.prod B C) (projSort j B C)) (a' := 0) (b' := 1) rfl rfl).mpr
      (caseArrow_projArrow j).1.toRcShaped
  obtain ⟨hex, hall⟩ := composite_perStarArrows (c := 2) h0 h1 h2 (perStarArrow_of_rcShaped h0 hf')
    hfne (perStarArrow_of_rcShaped h1 hπ') ⟨0, rfl⟩
  refine ⟨fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  · obtain ⟨hEp, hrel, pair, hinj, -, hstars⟩ := hall E hE
    have hrel' : ∀ x z, ArrowRel genSignature (arrowLocation (arrowTyping A (projSort j B C)) 0 1)
        (rootSite 0) (rootSite 1) E x z ↔
        ∃ y, ArrowRel genSignature (arrowLocation (arrowTyping A (.prod B C)) 0 1) (rootSite 0)
            (rootSite 1) f x y ∧
          ArrowRel genSignature (arrowLocation (arrowTyping (.prod B C) (projSort j B C)) 0 1)
            (rootSite 0) (rootSite 1) (projArrow j) y z := by
      rw [← arrowLocation_arrowTyping h0 h2, ← arrowLocation_arrowTyping h0 h1,
        ← arrowLocation_arrowTyping h1 h2]
      exact hrel
    -- one occurrence at most: every occurrence is keyed by the pair of the two stars
    have hpair : ∀ o, pair o = (0, 0) := fun o => by
      obtain ⟨sf, sg, hsf, hsg, -⟩ := hstars o
      exact Prod.ext (hone _ (by show (f (pair o).1).isSome = true; rw [hsf]; rfl))
        (projArrow_apply hsg).1
    have hsub : ∀ o o' : E.Occurrence, o = o' := fun o o' =>
      hinj o o' ((hpair o).trans (hpair o').symm)
    -- a star: `R_f` has a pair, whose output is a pair of values, which `π_j` projects
    obtain ⟨x, y, hxy⟩ := exists_arrowRel_of_rcShaped (κ := arrowTyping A (.prod B C)) (a := 0)
      (b := 1) rfl rfl hf hfne
    obtain ⟨c, d, rfl, hc, hd⟩ := isValue_prod_inv (isValue_of_arrowRel
      (arrowLocation_sortAt_input.trans rfl) (arrowLocation_sortAt_output.trans rfl) hxy).2
    obtain ⟨k, s, -, hs, -⟩ := (hrel' x _).mpr ⟨_, hxy, (arrowRel_projArrow j _ _).mpr
      ⟨c, d, rfl, hc, hd, rfl⟩⟩
    have hEne : ∃ k, Occurs E k := ⟨k, by show (E k).isSome = true; rw [hs]; rfl⟩
    refine ⟨(rcShaped_arrow_congr (κ := κ) (a := 0) (b := 2)
      (κ' := arrowTyping A (projSort j B C)) (a' := 0) (b' := 1) rfl rfl).mp
      (rcShaped_of_arrowShape h0 h2 hEp.shape hEp.typed hEp.support hEne
        fun {k k' p p' π π'} hne h h' _ => hne (congrArg Subtype.val
          (hsub ⟨k, RawConstellation.isSome_of_rayRef h⟩
            ⟨k', RawConstellation.isSome_of_rayRef h'⟩))), hEne, hrel'⟩

/-- **η fails outside functions: the pairing of the two projections of a member that is not a
function is not `≃_c` to it** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; the review of #519, item 6: "calibrate η failure outside functionality: the single fresh
output pair with shared variable has diagonal relation, but pairing its two independent projections
gives full square (use existing #495/#511 results, do not infer raw execution existence without
witnesses/HMGU)"), with `h = [+i(⋆), −o(pair(x, x))] : 1 → 2 × 2` (`calSharedPair`).
- *`h` is an R_c-shaped member of `⊢ 1^⊥, 2 × 2` with the diagonal relation*: it relates `⋆` to
  `pair(b, b)` for each value `b` of `2`, and to nothing else (#495's `arrowRel_groundSplit_iff`,
  the instances of `pair(x, x)`). It is not a case-defined arrow, its relation not being a
  function.
- *Existence*, with principal unifiers: `h` has a composite with each projection
  (`composite_oneStar_projArrow`, #503's per-star composition), and every pair of such composites
  has a pairing execution (`pairing_exists_execution`).
- *Every pairing execution of every composite `E₁` of `h` with `π₁` and every composite `E₂` of
  `h` with `π₂`*, the witnesses supplied: its relation is the full square, `⋆` to `pair(b, b')`
  for all values `b` and `b'` of `2` (`pairing_rcShaped_member`, each `E_j` an R_c-shaped member
  relating `⋆` to every value of `2`), so it is not `≃_c` to `h` (D1-b, `equivC_iff_arrowRel`):
  `pair(inl ⋆, inr ⋆)` is in the square and not in the diagonal.
So `pairing_eta` needs `h` case-defined: the two projections of `h` forget that its two components
are one value, and their pairing, whose two operands have their variables apart, cannot recover
it. It is the pairing's form of #511's `calFreshArrow_two_prod`, where `Diag_B ∘ f`, the diagonal,
and `(f × f) ∘ Diag_A`, the square, are not `≃_c` for a fresh output of type `2`. -/
theorem calPairing_etaFails :
    (RcShaped (arrowTyping .one (.prod Fixtures.two Fixtures.two)) (arrowPlacement 0 1)
        calSharedPair ∧
      arrowSequent (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1 calSharedPair ∧
      (∀ x y, ArrowRel genSignature
          (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
          (rootSite 1) calSharedPair x y ↔
        x = unitTerm ∧ ∃ b, IsValue genSignature Fixtures.two b ∧ y = pairTerm b b) ∧
      ¬ CaseArrow (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1 calSharedPair) ∧
    (HMGU → (∃ E₁, CompositeExecution 1 calSharedPair (projArrow false) E₁) ∧
      (∃ E₂, CompositeExecution 1 calSharedPair (projArrow true) E₂) ∧
      ∀ E₁ E₂, CompositeExecution 1 calSharedPair (projArrow false) E₁ →
        CompositeExecution 1 calSharedPair (projArrow true) E₂ →
        ∃ P, PairingExecution 0 E₁ E₂ P) ∧
    ∀ E₁ E₂ P, CompositeExecution 1 calSharedPair (projArrow false) E₁ →
      CompositeExecution 1 calSharedPair (projArrow true) E₂ → PairingExecution 0 E₁ E₂ P →
      (∀ x y, ArrowRel genSignature
          (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
          (rootSite 1) P x y ↔
        x = unitTerm ∧ ∃ b b', IsValue genSignature Fixtures.two b ∧
          IsValue genSignature Fixtures.two b' ∧ y = pairTerm b b') ∧
      ¬ EquivC (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) P
        calSharedPair := by
  have h0 : arrowTyping .one (.prod Fixtures.two Fixtures.two) 0 =
      some (.one : CaseSort genSignature.Base) := rfl
  have h1 : arrowTyping .one (.prod Fixtures.two Fixtures.two) 1 =
      some (.prod Fixtures.two Fixtures.two) := rfl
  have hdom : ∀ c ∈ [unitTerm], IsValue genSignature .one c ∧
      InT genSignature ((fun _ => diagCtx Fixtures.two) c) (.prod Fixtures.two Fixtures.two)
        ((fun _ => pairTerm X X) c) := fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact ⟨.unit, .pair (diagCtx_inT sortInhabited_gen Fixtures.two)
      (diagCtx_inT sortInhabited_gen Fixtures.two)⟩
  have hhs : RcShaped (arrowTyping .one (.prod Fixtures.two Fixtures.two)) (arrowPlacement 0 1)
      calSharedPair :=
    rcShaped_groundSplit h0 h1 (List.cons_ne_nil _ _) (List.pairwise_singleton _ _) hdom
  have hhne : ∃ k, Occurs calSharedPair k := ⟨0, rfl⟩
  have hone : ∀ k, Occurs calSharedPair k → k = 0 := fun k hk =>
    Nat.lt_one_iff.mp (occurs_groundSplit.mp hk)
  have hhrel : ∀ x y, ArrowRel genSignature
      (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
      (rootSite 1) calSharedPair x y ↔
      x = unitTerm ∧ ∃ b, IsValue genSignature Fixtures.two b ∧ y = pairTerm b b := fun x y => by
    rw [calSharedPair, arrowRel_groundSplit_iff h0 h1 hdom, List.mem_singleton]
    exact and_congr_right fun _ => instanceSet_pairXX_iff y
  have hhm : arrowSequent (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1
      calSharedPair :=
    (arrowSequent_iff_exhaustiveAt h0 h1 hhs).mpr ((exhaustiveAt_iff_arrowRel
      (arrowShape_of_rcShaped h0 h1 hhs)).mpr fun c hc =>
        ⟨_, (hhrel c _).mpr ⟨eq_unitTerm_of_isValue_one hc, inlTerm unitTerm, .inl .unit, rfl⟩⟩)
  -- the two projections' composites: R_c-shaped members relating `⋆` to every value of `2`
  have hproj : ∀ (j : Bool) (E : RawConstellation signature),
      CompositeExecution 1 calSharedPair (projArrow j) E →
      RcShaped (arrowTyping .one Fixtures.two) (arrowPlacement 0 1) E ∧
        arrowSequent (arrowTyping .one Fixtures.two) 0 1 E ∧
        ∀ x z, ArrowRel genSignature (arrowLocation (arrowTyping .one Fixtures.two) 0 1)
            (rootSite 0) (rootSite 1) E x z ↔
          x = unitTerm ∧ IsValue genSignature Fixtures.two z := fun j E hE => by
    obtain ⟨hEs, -, hErel⟩ := (composite_oneStar_projArrow j hhs hone).2 E hE
    have hEs' : RcShaped (arrowTyping .one Fixtures.two) (arrowPlacement 0 1) E := by
      cases j <;> exact hEs
    have hErel' : ∀ x z, ArrowRel genSignature (arrowLocation (arrowTyping .one Fixtures.two) 0 1)
        (rootSite 0) (rootSite 1) E x z ↔
        x = unitTerm ∧ IsValue genSignature Fixtures.two z := fun x z => by
      have hrel₀ : ArrowRel genSignature (arrowLocation (arrowTyping .one Fixtures.two) 0 1)
          (rootSite 0) (rootSite 1) E x z ↔
          ∃ y, ArrowRel genSignature
              (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
              (rootSite 1) calSharedPair x y ∧
            ArrowRel genSignature (arrowLocation (arrowTyping (.prod Fixtures.two Fixtures.two)
              (projSort j Fixtures.two Fixtures.two)) 0 1) (rootSite 0) (rootSite 1)
              (projArrow j) y z := by
        cases j <;> exact hErel x z
      rw [hrel₀]
      constructor
      · rintro ⟨y, hy, hyz⟩
        obtain ⟨hx, b, hb, rfl⟩ := (hhrel x y).mp hy
        obtain ⟨c, d, hcd, -, -, rfl⟩ := (arrowRel_projArrow j _ z).mp hyz
        obtain ⟨rfl, rfl⟩ := pairTerm_inj hcd
        exact ⟨hx, by cases j <;> exact hb⟩
      · rintro ⟨hx, hz⟩
        exact ⟨pairTerm z z, (hhrel x _).mpr ⟨hx, z, hz, rfl⟩,
          (arrowRel_projArrow j _ z).mpr ⟨z, z, rfl, hz, hz, by cases j <;> rfl⟩⟩
    refine ⟨hEs', (arrowSequent_iff_exhaustiveAt rfl rfl hEs').mpr ((exhaustiveAt_iff_arrowRel
      (arrowShape_of_rcShaped rfl rfl hEs')).mpr fun c hc =>
        ⟨inlTerm unitTerm, (hErel' c _).mpr ⟨eq_unitTerm_of_isValue_one hc, .inl .unit⟩⟩), hErel'⟩
  refine ⟨⟨hhs, hhm, hhrel, fun hc => ?_⟩, fun hMGU => ?_, fun E₁ E₂ P h₁ h₂ hP => ?_⟩
  · have hfun := (valueFunction_arrowRel hc).2.2 unitTerm _ _
      ((hhrel _ _).mpr ⟨rfl, inlTerm unitTerm, .inl .unit, rfl⟩)
      ((hhrel _ _).mpr ⟨rfl, inrTerm unitTerm, .inr .unit, rfl⟩)
    exact inlTerm_ne_inrTerm (pairTerm_inj hfun).1
  · refine ⟨(composite_oneStar_projArrow false hhs hone).1 hMGU,
      (composite_oneStar_projArrow true hhs hone).1 hMGU, fun E₁ E₂ h₁ h₂ => ?_⟩
    obtain ⟨hE₁s, -, -⟩ := hproj false E₁ h₁
    obtain ⟨hE₂s, -, -⟩ := hproj true E₂ h₂
    exact (pairing_exists_execution hMGU SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl
      hE₁s (exists_occurs_of_rcShaped hE₁s) rfl rfl hE₂s (exists_occurs_of_rcShaped hE₂s)).2.2
  · obtain ⟨hE₁s, hE₁m, hE₁rel⟩ := hproj false E₁ h₁
    obtain ⟨hE₂s, hE₂m, hE₂rel⟩ := hproj true E₂ h₂
    obtain ⟨hPs, -, hPrel⟩ := pairing_rcShaped_member
      (κ := arrowTyping .one (.prod Fixtures.two Fixtures.two)) rfl rfl hE₁s hE₁m rfl rfl hE₂s
      hE₂m rfl rfl hP
    have hrel : ∀ x y, ArrowRel genSignature
        (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
        (rootSite 1) P x y ↔
        x = unitTerm ∧ ∃ b b', IsValue genSignature Fixtures.two b ∧
          IsValue genSignature Fixtures.two b' ∧ y = pairTerm b b' := fun x y => by
      rw [hPrel]
      constructor
      · rintro ⟨e₁, e₂, rfl, he₁, he₂⟩
        obtain ⟨hx, hb⟩ := (hE₁rel x e₁).mp he₁
        obtain ⟨-, hb'⟩ := (hE₂rel x e₂).mp he₂
        exact ⟨hx, e₁, e₂, hb, hb', rfl⟩
      · rintro ⟨hx, b, b', hb, hb', rfl⟩
        exact ⟨b, b', rfl, (hE₁rel x b).mpr ⟨hx, hb⟩, (hE₂rel x b').mpr ⟨hx, hb'⟩⟩
    refine ⟨hrel, fun hEq => ?_⟩
    have hiff := (equivC_iff_arrowRel SortOracle.gen h0 h1 hPs hhs (exists_occurs_of_rcShaped hPs)
      hhne).mp hEq unitTerm (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
    obtain ⟨-, b, -, hb⟩ := (hhrel _ _).mp
      (hiff.mp ((hrel _ _).mpr ⟨rfl, _, _, .inl .unit, .inr .unit, rfl⟩))
    obtain ⟨e₁, e₂⟩ := pairTerm_inj hb
    exact inlTerm_ne_inrTerm (e₁.trans e₂.symm)

/-! ### Scoping: operands with the same sites and the same variable names -/

/-- **Scoping: two operands with the same sites and the same variable names are unified with their
variables apart** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the
review of #519, item 1: "Use independently scoped variables even when the operands' external site
labels and local variable names coincide"), with both operands the one constellation
`f = [+i(x), −o(y)] : 1 → 2`, #497's `calFreshOutput`: the same sites `(0, [])` and `(1, [])`, the
same guard variable `x` and the same output variable `y`.
- *Existence*, with principal unifiers: an `f × f` and a pairing execution
  (`pairing_exists_execution`).
- *Every pairing execution of `f` and `f`*, for every `f × f`, relates `⋆` to `pair(b, b')` for
  all values `b` and `b'` of `2`, and to nothing else (`pairing_execution`, with `f`'s relation,
  `calFreshOutput_arrowRel`): the full square, four pairs. In particular it relates `⋆` to
  `pair(inl ⋆, inr ⋆)`.
The joint refinement puts the two guards in two scopes (`guardEquation`), so the two copies of
`y` are two variables. Were they one, the output would be `pair(y, y)` and the relation the
diagonal, two pairs, without `pair(inl ⋆, inr ⋆)` (by hand; `calPairing_etaFails` has that
relation, for the arrow whose output is `pair(x, x)`). -/
theorem calPairing_sameVariables :
    (HMGU → (∃ F, ProdOf (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
        (rootSite 1) calFreshOutput calFreshOutput F) ∧
      ∃ P, PairingExecution 0 calFreshOutput calFreshOutput P) ∧
    ∀ P, PairingExecution 0 calFreshOutput calFreshOutput P →
      (∀ x y, ArrowRel genSignature
          (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1) (rootSite 0)
          (rootSite 1) P x y ↔
        x = unitTerm ∧ ∃ b b', IsValue genSignature Fixtures.two b ∧
          IsValue genSignature Fixtures.two b' ∧ y = pairTerm b b') ∧
      ArrowRel genSignature (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1)
        (rootSite 0) (rootSite 1) P unitTerm (pairTerm (inlTerm unitTerm) (inrTerm unitTerm)) := by
  have h0 : arrowTyping .one Fixtures.two 0 = some (.one : CaseSort genSignature.Base) := rfl
  have h1 : arrowTyping .one Fixtures.two 1 = some Fixtures.two := rfl
  have hfs : RcShaped (arrowTyping .one Fixtures.two) (arrowPlacement 0 1) calFreshOutput :=
    calFreshOutput_rcShaped h0 h1
  have hfne : ∃ k, Occurs calFreshOutput k := ⟨0, rfl⟩
  have hfrel : ∀ x y, ArrowRel genSignature (arrowLocation (arrowTyping .one Fixtures.two) 0 1)
      (rootSite 0) (rootSite 1) calFreshOutput x y ↔
      x = unitTerm ∧ IsValue genSignature Fixtures.two y := fun x y => by
    rw [calFreshOutput_arrowRel h0 h1]
    exact and_congr_left fun _ => ⟨eq_unitTerm_of_isValue_one, fun h => by rw [h]; exact .unit⟩
  have hrel : ∀ P, PairingExecution 0 calFreshOutput calFreshOutput P → ∀ x y,
      ArrowRel genSignature (arrowLocation (arrowTyping .one (.prod Fixtures.two Fixtures.two)) 0 1)
          (rootSite 0) (rootSite 1) P x y ↔
        x = unitTerm ∧ ∃ b b', IsValue genSignature Fixtures.two b ∧
          IsValue genSignature Fixtures.two b' ∧ y = pairTerm b b' := fun P hP x y => by
    rw [(pairing_execution SortOracle.gen SortCode.gen sortInhabited_gen h0 h1 hfs hfne h0 h1 hfs
      hfne (κ := arrowTyping .one (.prod Fixtures.two Fixtures.two)) rfl rfl hP).2.2.2 x y]
    constructor
    · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
      obtain ⟨hx, hb⟩ := (hfrel x e₁).mp h₁
      obtain ⟨-, hb'⟩ := (hfrel x e₂).mp h₂
      exact ⟨hx, e₁, e₂, hb, hb', rfl⟩
    · rintro ⟨hx, b, b', hb, hb', rfl⟩
      exact ⟨b, b', rfl, (hfrel x b).mpr ⟨hx, hb⟩, (hfrel x b').mpr ⟨hx, hb'⟩⟩
  refine ⟨fun hMGU => ?_, fun P hP => ⟨hrel P hP, ?_⟩⟩
  · obtain ⟨hF, -, hP⟩ := pairing_exists_execution hMGU SortOracle.gen SortCode.gen
      sortInhabited_gen h0 h1 hfs hfne h0 h1 hfs hfne
    exact ⟨hF, hP⟩
  · exact (hrel P hP _ _).mpr ⟨rfl, _, _, .inl .unit, .inr .unit, rfl⟩

/-! ## The four re-expressed abbreviations keep their meaning

`diagInChain`, `diagInSorted`, `pairingCutChain` and `pairingCutSorted` are now instances of the
general `diagInAtChain` and `diagInAtSorted` (the review of #519, item 7). Each is, by definition,
its body before the consolidation, copied here from #519's head 67d26409: every `example` below is
closed by `rfl`. They add no declaration. -/

section DefinitionalCompatibility

variable {S : SortSignature}

section DiagIn

variable {a : Nat} {A B : CaseSort S.Base} {F : RawConstellation signature}

example (hJ : JointShape (rootSite 5) [rootSite 3] F) (hT : Typed S (prodLoc A B) F)
    (hne : ∃ c, Occurs F c) :
    diagInChain (a := a) hJ hT hne =
      upChain (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
        (by decide) (by decide) (.var 0) plainTerm_pairXX :=
  rfl

example (hinh : ∀ τ, SortInhabited S τ) (hJ : JointShape (rootSite 5) [rootSite 3] F)
    (hT : Typed S (prodLoc A B) F) (hne : ∃ c, Occurs F c) :
    diagInSorted (a := a) hinh hJ hT hne =
      (upSorted (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
        (by decide) (by decide) (.var 0) plainTerm_pairXX (.prod A A) (hinh _)
        (fun c hc => by
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨Γ, hΓ⟩ := hT c s hs
          exact ⟨Γ, jointShape_typed_diagIn hJ fun p x hx => by
            obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
            exact hi ▸ hΓ i⟩)
        ⟨diagCtx A, .pair (diagCtx_inT hinh A) (diagCtx_inT hinh A),
          .inl ⟨true, rootSite 0, X, rfl, .inl rfl, .inl ⟨A, union_single_sortAt_left,
            diagCtx_inT hinh A⟩⟩⟩ :
        (diagInChain (a := a) hJ hT hne).C.Sorted (diagLoc A B)
          (cutSites (.negAtom a) (4, []) (5, []))) :=
  rfl

end DiagIn

section PairingCut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A τ : CaseSort S.Base}
  {F : RawConstellation signature}

example (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) :
    pairingCutChain (a := a) hJ hT hne =
      upChain (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
        (by decide) (by decide) (.var 0) plainTerm_pairXX :=
  rfl

example (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) :
    pairingCutSorted (a := a) hinh hA hτ hJ hT hne =
      (upSorted (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
        (by decide) (by decide) (.var 0) plainTerm_pairXX (.prod A A) (hinh _)
        (fun c hc => by
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨Γ, hΓ⟩ := hT c s hs
          exact ⟨Γ, jointShape_typed_pairingCut hτ hJ fun p x hx => by
            obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
            exact hi ▸ hΓ i⟩)
        ⟨diagCtx A, .pair (diagCtx_inT hinh A) (diagCtx_inT hinh A),
          .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
            .inl ⟨A, arrowLocation_sortAt_input.trans hA, diagCtx_inT hinh A⟩⟩⟩ :
        (pairingCutChain (a := a) hJ hT hne).C.Sorted (arrowLocation κ a b)
          (cutSites (.negAtom a) (4, []) (5, []))) :=
  rfl

end PairingCut

end DefinitionalCompatibility

end TranscendentalSyntax.MLL.CaseTyped
