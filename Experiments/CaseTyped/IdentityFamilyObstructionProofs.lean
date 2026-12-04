import Experiments.CaseTyped.IdentityFamilyObstruction
import Experiments.CaseTyped.FibreComprehensionProofs

/-!
# R_c⁺: the identity family of a type with two distinct closed values is not admitted, proved

The case-typed regime R_c⁺ (#58, question IV, gate D1) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. This module proves the targets of
`CaseTyped.IdentityFamilyObstruction` at the quotient owner, over any sort signature `S` with a
closed value of each sort: #562's empty-fibre obstruction applied to the diagonal.

**What it proves.**
- *The diagonal* (`diagonalMap_holds`): the star `[+(0)(x), −(1)(pair(x, x))]` is a one-star
  arrow whose guard `x`, of the sort `A`, has every closed value of `A` as an instance and whose
  output has no other variable, so a case-defined arrow `A → A × A` (`caseArrow_diagonal`), with
  the relation `x ↦ pair(x, x)` (`arrowRel_diagonal`, `rel_diagonal`); its class is #555's pairing
  `⟨1_A, 1_A⟩`, the two classes having one relation, which Result S makes injective
  (`pair_id_eq_diagonal`).
- *The fibres* of the diagonal over a closed value `pair(a, b)`: `{a}` when `a = b`
  (`rel_diagonal_pair_self_iff`), empty when `a ≠ b` (`not_rel_diagonal_of_ne`); so the point
  `(a, b)` and the diagonal's relation meet at no closed value (`point_diagonal_disjoint`).
- *The obstruction* (`diagonalNotAdmitted_holds`): by #562's `noConeDisjoint`, no cone over the
  diagonal and the point `(a, b)`, so no pullback; by #562's `admittedFibres`, a carrable class has
  inhabited fibres over the closed values, so the diagonal is not carrable, and an admitted family
  is carrable, so it is not admitted.
- *At `2 = 1 + 1`* (`identityFamilyTwo_holds`): the fibres over `(a, a)` and `(b, b)` are `{a}`
  and `{b}`, those over `(a, b)` and `(b, a)` empty, `inl ⋆ ≠ inr ⋆`; and the obstruction at `2`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for IC6 and for the
generic point; Result S `hs`, for the relation of a class; a sort oracle `O` and a code `K` where
#559's lemma on the pairing's relation takes them; and the statements that the operations on the
classes read, at every proof. No `HMGU`.

**Source contract.** `CaseTyped.IdentityFamilyObstruction`'s, whose targets these prove: the review
of #568 (7404350076), item 5, and the review that the user shared on 2026-12-04. The obstruction is
#562's, used as it stands: `FibreComprehension.noConeDisjoint_holds` and
`FibreComprehension.admittedFibres_holds`, with `FibreComprehension.rel_const`. The one-star arrows
are `CaseTyped.ConstantArrowsAt`'s (`caseArrow_twoRayStar_at`, `arrowRel_twoRayStar`,
`arrowRel_twoRayStar_inv`), the generic point `CaseTyped.Exactness`'s (`inT_genericPoint`,
`instanceSet_genericPoint_iff`), and the classes' relations the owner's (`ArrowQuotientHom.rel_id`,
`ArrowQuotientHom.rel_injective`, `arrowQuotientSeparation_at`) and #559's
(`ArrowQuotientDistributive.rel_pair`).

**What is not claimed.** What `CaseTyped.IdentityFamilyObstruction` does not state: no closure of
D1, P3 or C3; nothing about HoTT, and nothing about identity types beyond that module's sentence;
not that the obstruction excludes #568's natural model or a category with families in general;
nothing at a signature with an uninhabited sort; not that composites or pairings exist with no
`HMGU`.

**Choices made here.**
- *The obstruction is read from #562's targets*, `noConeDisjoint_holds` and
  `admittedFibres_holds`, as the brief's proof goes, not from their lemmas.
- *The diagonal's case-definedness is the one-star lemma's*, as #555's injections' are: the guard
  is the generic point of `A`, so exhaustive by its instances, and the output `pair(x, x)` has the
  guard's one variable, so determinate.
- *Names*: every declaration is in the namespace `IdentityFamilyObstruction`.

**Choice.** By the axiom probe, no `Classical.choice` in `arrowRel_diagonal`, `rel_diagonal`,
`rel_diagonal_pair_self_iff`, `not_rel_diagonal_of_ne` and `point_diagonal_disjoint`. IC6
(`caseArrow_diagonal`, through `caseArrow_twoRayStar_at`), D1-b (`pair_id_eq_diagonal`, through
`arrowQuotientSeparation_at`), #555's pairing and the owner's category bring it into the other five.

**Ledger** (plan §4). Scope: base. Generated here: `diagonalMap_holds`, `diagonalNotAdmitted_holds`
and `identityFamilyTwo_holds` (G1.comp, given S0.*, S1.syntax and S1.wire); `caseArrow_diagonal`
(G1.comp, given S0.* and S1.syntax); `pair_id_eq_diagonal` (G1.comp, given S0.*, S1.syntax and
S1.wire). Support, proved: `arrowRel_diagonal`, `rel_diagonal`, `rel_diagonal_pair_self_iff`,
`not_rel_diagonal_of_ne` and `point_diagonal_disjoint` (S0.sequent). Supplied here: nothing. The
three targets of `CaseTyped.IdentityFamilyObstruction` are proved here.

**Imports.** `CaseTyped.IdentityFamilyObstruction`, for the statements; and
`CaseTyped.FibreComprehensionProofs`, for #562's proofs (`noConeDisjoint_holds`,
`admittedFibres_holds`, `rel_const`), and through it #559's `rel_pair`
(`CaseTyped.ArrowQuotientDistributiveProofs`), #555's `isValue_of_rel`, the owner's proofs
(`CaseTyped.ArrowQuotientProofs`), the one-star and constant arrows (`CaseTyped.ConstantArrowsAt`),
the generic point (`CaseTyped.Exactness`), `diagStar_eq` (`CaseTyped.HubChains`) and the term lemmas
(`subst_pairTerm`, `hasVar_pairTerm`, `pairTerm_inj`, `inlTerm_ne_inrTerm`). No module of an
extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (PairingClassesAt PairingClosureAt)
open FibreComprehension (ConstAt const twoSort)

namespace IdentityFamilyObstruction

/-! ## The diagonal: a representative, its relation and its class -/

section Diagonal

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The diagonal is a case-defined arrow `A → A × A`, over a signature with a closed value of
each sort** (generated; ledger G1.comp, given S0.* and S1.syntax): `Diag` is the one-star arrow
`[+(0)(x), −(1)(pair(x, x))]` (`diagStar_eq`), typed under the generic point's context `x : A`, its
output's one variable the guard's, and every closed value of `A` an instance of its guard
(`caseArrow_twoRayStar_at`). -/
theorem caseArrow_diagonal (hd : ∀ s, IsValue S s (d s)) (A : CaseSort S.Base) :
    DiagonalAt S A := by
  have hx : InT S (genericCtx A) A X := inT_genericPoint ⟨d A, hd A⟩
  rw [DiagonalAt, diagStar_eq]
  exact caseArrow_twoRayStar_at hd rfl rfl hx (.pair hx hx)
    (fun _ h => (hasVar_pairTerm.mp h).elim id id)
    fun v hv => (instanceSet_genericPoint_iff ⟨d A, hd A⟩ v).mpr hv

/-- **The relation of the diagonal** (support; ledger S0.sequent): it relates every closed value `x`
of `A` to `pair(x, x)`, and nothing else (`arrowRel_twoRayStar`, `arrowRel_twoRayStar_inv`). An
equality of relations. No choice. -/
theorem arrowRel_diagonal (hd : ∀ s, IsValue S s (d s)) (A : CaseSort S.Base)
    (x y : Term signature) :
    arrowQuotientRel A (.prod A A) (diagStar (rootSite 0) (rootSite 1)) x y ↔
      IsValue S A x ∧ y = pairTerm x x := by
  have hx : InT S (genericCtx A) A X := inT_genericPoint ⟨d A, hd A⟩
  rw [diagStar_eq]
  constructor
  · intro h
    have hv := (ArrowQuotientUniversal.isValue_of_rel h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    exact ⟨hv, subst_pairTerm σ X X⟩
  · rintro ⟨hv, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff ⟨d A, hd A⟩ x).mpr hv
    have h := arrowRel_twoRayStar (κ := arrowQuotientTyping A (.prod A A)) (a := 0) (b := 1)
      rfl rfl hx (.pair hx hx) hσ
    rwa [subst_pairTerm] at h

/-- **The relation of the diagonal's class** (support; ledger S0.sequent): `arrowRel_diagonal`, the
relation of a representative's class being the representative's. No choice. -/
theorem rel_diagonal (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    {A : CaseSort S.Base} (h : DiagonalAt S A) (x y : Term signature) :
    ArrowQuotientHom.rel hs (diagonal h) x y ↔ IsValue S A x ∧ y = pairTerm x x :=
  arrowRel_diagonal hd A x y

/-- **The diagonal's class is #555's pairing `⟨1_A, 1_A⟩`, over a signature with a sort oracle, a
code of its sorts and a closed value of each sort** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): at every proof of the statements that the identity class and the pairing
read, the pairing relates `x` to `pair(e₁, e₂)` exactly when the identity relates `x` to both
(#559's `rel_pair`), so to `pair(x, x)` (`ArrowQuotientHom.rel_id`), as the diagonal does; Result S,
from the oracle, makes the relation of a class injective. No `HMGU`: the existence of pairings on
the classes is the hypothesis `hpc`. -/
theorem pair_id_eq_diagonal (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    {A : CaseSort S.Base} (h : DiagonalAt S A) :
    ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientHom.id hι A) (ArrowQuotientHom.id hι A) =
      diagonal h := by
  have hs : arrowQuotientSeparationAt S := arrowQuotientSeparation_at O
  refine ArrowQuotientHom.rel_injective hs (funext fun x => funext fun y => propext ?_)
  rw [ArrowQuotientDistributive.rel_pair O K hd hs hpc hpk, rel_diagonal hd hs h]
  constructor
  · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
    obtain ⟨rfl, hx⟩ := (ArrowQuotientHom.rel_id hs hι A x e₁).mp h₁
    obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι A x e₂).mp h₂
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    have hxx := (ArrowQuotientHom.rel_id hs hι A x x).mpr ⟨rfl, hx⟩
    exact ⟨x, x, rfl, hxx, hxx⟩

end Diagonal

/-- **`diagonalMap`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
R_c-shaped, a member and determinate, so a representative (`caseArrow_diagonal`), with its relation
(`arrowRel_diagonal`) and the class of #555's `⟨1_A, 1_A⟩` (`pair_id_eq_diagonal`). -/
theorem diagonalMap_holds : diagonalMap := by
  intro S d hd A
  have hcase := caseArrow_diagonal hd A
  exact ⟨⟨hcase.1.toRcShaped, hcase.2⟩, hcase.1.determinate, hcase, arrowRel_diagonal hd A,
    fun O K hι hpc hpk h => pair_id_eq_diagonal O K hd hι hpc hpk h⟩

/-! ## The fibres, and the obstruction -/

section Obstruction

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The diagonal's fibre over `pair(c, c)` is `{c}`** (support; ledger S0.sequent): for a closed
value `c` of `A`, the diagonal relates `e` to `pair(c, c)` exactly when `e = c` (`rel_diagonal`,
`pairTerm_inj`). No choice. -/
theorem rel_diagonal_pair_self_iff (hd : ∀ s, IsValue S s (d s))
    (hs : arrowQuotientSeparationAt S) {A : CaseSort S.Base} (h : DiagonalAt S A)
    {c : Term signature} (hc : IsValue S A c) (e : Term signature) :
    ArrowQuotientHom.rel hs (diagonal h) e (pairTerm c c) ↔ e = c := by
  rw [rel_diagonal hd hs h]
  constructor
  · rintro ⟨-, he⟩
    exact (pairTerm_inj he).1.symm
  · rintro rfl
    exact ⟨hc, rfl⟩

/-- **The diagonal's fibre over `pair(a, b)` is empty when `a ≠ b`** (support; ledger S0.sequent):
the diagonal relates `e` to `pair(e, e)` only (`rel_diagonal`), and `pair` is injective
(`pairTerm_inj`). No choice. -/
theorem not_rel_diagonal_of_ne (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    {A : CaseSort S.Base} (h : DiagonalAt S A) {a b : Term signature} (hab : a ≠ b)
    (e : Term signature) : ¬ ArrowQuotientHom.rel hs (diagonal h) e (pairTerm a b) := fun he => by
  obtain ⟨-, he⟩ := (rel_diagonal hd hs h e _).mp he
  obtain ⟨rfl, rfl⟩ := pairTerm_inj he
  exact hab rfl

/-- **The point `(a, b)` and the diagonal meet at no closed value when `a ≠ b`** (support; ledger
S0.sequent): the point relates `⋆` to `pair(a, b)` only (#562's `rel_const`), in the diagonal's
empty fibre (`not_rel_diagonal_of_ne`). The hypothesis of #562's `noConeDisjoint`. No choice. -/
theorem point_diagonal_disjoint (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    {A : CaseSort S.Base} (h : DiagonalAt S A) {a b : Term signature} (ha : IsValue S A a)
    (hb : IsValue S A b) (hab : a ≠ b) (hpt : ConstAt S .one (.prod A A) (pairTerm a b))
    (x y z : Term signature) (hx : ArrowQuotientHom.rel hs (const hpt) x z)
    (hy : ArrowQuotientHom.rel hs (diagonal h) y z) : False := by
  obtain ⟨-, rfl⟩ := (FibreComprehension.rel_const hd hs hpt (.pair ha hb) x z).mp hx
  exact not_rel_diagonal_of_ne hd hs h hab y hy

end Obstruction

/-- **`diagonalNotAdmitted`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): the fibre over `pair(a, b)` is empty (`not_rel_diagonal_of_ne`); a carrable class has
inhabited fibres over the closed values (#562's `admittedFibres_holds`, its second part), so the
diagonal is not carrable, and an admitted family is carrable (its first part), so it is not
admitted; the point and the diagonal meet at no closed value (`point_diagonal_disjoint`), so no
cone and no pullback (#562's `noConeDisjoint_holds`). -/
theorem diagonalNotAdmitted_holds : diagonalNotAdmitted := by
  intro S d hd hs hι hex hA hc hl A a b ha hb hab h hpt
  have hempty := not_rel_diagonal_of_ne hd hs h hab
  have hcar : ¬ (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) (diagonal h) :=
    fun hcar => by
      obtain ⟨e, he⟩ := FibreComprehension.admittedFibres_holds.2 S d hd hs hι hex hA hc hl A
        (.prod A A) (diagonal h) hcar (pairTerm a b) (.pair ha hb)
      exact hempty e he
  obtain ⟨hno, hnp⟩ := FibreComprehension.noConeDisjoint_holds S d hd hs hι hex hA hc hl
    (.prod A A) .one A (const hpt) (diagonal h) (point_diagonal_disjoint hd hs h ha hb hab hpt)
  exact ⟨fun hadm => hcar (FibreComprehension.admittedFibres_holds.1 _ _ hadm), hcar, hempty, hno,
    hnp⟩

/-- **`identityFamilyTwo`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
`a = inl ⋆` and `b = inr ⋆` are closed values of `2 = 1 + 1`, so the fibres over `(a, a)` and
`(b, b)` are `{a}` and `{b}` (`rel_diagonal_pair_self_iff`); `a ≠ b` (`inlTerm_ne_inrTerm`), so the
fibres over `(a, b)` and `(b, a)` are empty (`not_rel_diagonal_of_ne`); and `diagonalNotAdmitted`
at `2`, with the point `(a, b)` the constant at `pair(a, b)`
(`CoproductContexts.caseArrow_constArrow_at`). -/
theorem identityFamilyTwo_holds : identityFamilyTwo := by
  intro S d hd hs h
  have ha : IsValue S (twoSort S) (inlTerm unitTerm) := .inl .unit
  have hb : IsValue S (twoSort S) (inrTerm unitTerm) := .inr .unit
  refine ⟨rel_diagonal_pair_self_iff hd hs h ha, rel_diagonal_pair_self_iff hd hs h hb,
    not_rel_diagonal_of_ne hd hs h inlTerm_ne_inrTerm,
    not_rel_diagonal_of_ne hd hs h (Ne.symm inlTerm_ne_inrTerm), fun hι hex hA hc hl => ?_⟩
  obtain ⟨hadm, hcar, -⟩ := diagonalNotAdmitted_holds S d hd hs hι hex hA hc hl (twoSort S) _ _ ha
    hb inlTerm_ne_inrTerm h (CoproductContexts.caseArrow_constArrow_at hd rfl rfl (.pair ha hb))
  exact ⟨hadm, hcar⟩

end IdentityFamilyObstruction

end TranscendentalSyntax.MLL.CaseTyped
