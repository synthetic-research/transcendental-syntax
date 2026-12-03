import Experiments.CaseTyped.ProductPairing
import Experiments.CaseTyped.LiteralCalibration

/-!
# R_c⁺: calibration of the pairing by execution

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the regression of `CaseTyped.ProductPairing`
that R7 asks for, the smallest nontrivial pairing, with existence and counts: the review of #511,
item 6, "construct pairing of independently supplied case-defined f,g by actual execution,
establish compatible branch-pair occurrence correspondence"; the review of #507, §6, "with actual
execution existence". Nothing imports it.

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

**Source contract.**
- The reviews of #511, item 6, and of #507, §6, quoted above.
- The DT/GC record 7236434619, §3, ll. 98–101: `Diag` and the joint refinement are supplied. DT's
  report, l. 58: "Diag_B∘f and (f×f)∘Diag_A are analogous, with outputs pair(t_k, t_k) and
  pair(t_k, t̃_k)"; with `g` for the second `f`, the outputs are `pair(f x, g x)`.

**What is not claimed.** Minimality among all pairings, beyond the remark above; β, η and the
universal property on the fixture, which `CaseTyped.ProductPairing` and
`CaseTyped.ProductUniversal` prove in general; any presentation up to `~ps`; any type beyond
`2 → 2 × 2`.

**Choices made here.**
- *The arrows*: the splits by cases on `2 = 1 + 1` (`Fixtures.two`), with the guards `inl(x)` and
  `inr(x)`: the identity, #511's `calSplitIdentity`, and the swap. They differ, so they are
  independent, and each guard of one meets exactly one guard of the other.
- *The placement*: the arrows and the pairing at `arrowTyping`, the atoms `0` and `1`; `f × g` and
  the cut at `CaseTyped.ProductPairing`'s sites, with the cut atom `0`.
- *Counts* are stated as lists of distinct occurrences that exhaust them, and the two occurrences'
  relations as their stars' joint relations.

**Choice.** `calSplit_caseArrow` uses `Classical.choice`, through IC6 and the determinacy
criterion, and `calPairing_idSwap` through executions, the correspondences and closure. The others
use none: `calInj`, `calSplit`, `calSplitIdentity_eq`, `calSplit_rayRef`, `occurs_calSplit`,
`calSplit_apply`, `calSplitCtx`, `inT_calInj`, `subst_calInj`, `hasVar_calInj`, `isValue_calInj`,
`calSplit_star_typed`, `arrowRel_calSplit`, `starJointRel_calSplitStar`, `calSplit_star` and
`not_pairStarRel_calSplit`.

**Ledger** (plan §4). Scope: base.
- Calibration (G1.comp): `calPairing_idSwap` (given S0.*, S1.syntax, S1.wire and L.hMGU: it composes
  with the supplied `Diag_A` and joint refinement, executes wired cuts and asks for `HMGU`);
  `calSplitIdentity_eq`, `calSplit_star_typed`, `arrowRel_calSplit`, `calSplit_caseArrow`,
  `starJointRel_calSplitStar`, `calSplit_star` and `not_pairStarRel_calSplit` (given S0.*); the
  data `calInj`, `calSplit` and `calSplitCtx`.
- Support, proved: `calSplit_rayRef`, `occurs_calSplit` and `calSplit_apply` (S0.sequent),
  `inT_calInj` (S0.universe), `subst_calInj` and `hasVar_calInj` (L.encoding), and `isValue_calInj`
  (S0.pres).
- Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ProductPairing`, for the pairing (`ProdOf`, `PairingExecution`,
`PairStarRel`, `exists_pairingExecution`, `prodOf_bijection`, `pairing_bijection`,
`pairing_caseArrow_arrowTyping`); through it `CaseTyped.ArrowCategory` (`arrowTyping`),
`CaseTyped.LiteralCopyLaw` (`determinate_iff_outputs`) and the foundation (`Fixtures.stars`,
`Fixtures.two`, `rcShaped_of_arrowShape`, `arrowSequent_iff_exhaustiveAt`,
`exhaustiveAt_iff_arrowRel`). `CaseTyped.LiteralCalibration`, for `calSplitIdentity` and
`not_unifiable_inl_inr`.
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

end TranscendentalSyntax.MLL.CaseTyped
