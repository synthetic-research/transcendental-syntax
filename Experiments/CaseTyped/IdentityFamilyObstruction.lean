import Experiments.CaseTyped.FibreComprehension

/-!
# R_c⁺: the identity family of a type with two distinct closed values is not admitted, stated

The case-typed regime R_c⁺ (#58, question IV, gate D1) is an experimental alternative in the
blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed; (c)
stays the established reconstruction in the main library. This module states, for review before any
proof, #562's empty-fibre obstruction applied to an identity family, as the review of #568 names it
(7404350076, item 5: "distinct-point identity requires an empty fibre") and as a review that the
user shared on 2026-12-04, not posted on GitHub, asks it ("Establish the discrete identity-family
obstruction"). The owner is `CaseTyped.ArrowQuotient`'s: the `≃_c`-classes of the case-defined
arrows at the fixed typing over a sort signature `S`, composition by execution, with #555's binary
products. It is one typed category built from interaction, not the unique or a logically prior
calculus. Statement first: this module holds the definitions and every target as a `def … : Prop`,
**with no proof but those a definition needs**. The statements were committed before any proof; the
three targets are now proved, each in full, in `CaseTyped.IdentityFamilyObstructionProofs`.

An identity family over a type with two distinct closed values needs an empty fibre, and the
owner's category has no empty object; P2, the empty sort, is the planned repair, and the identity
family will be tested again there.

**What it defines.**
- *The diagonal `A → A × A`, written out* (`DiagonalAt`, `diagonal`): the star
  `[+(0)(x), −(1)(pair(x, x))]`, the supplied diagonal `Diag` from `(0, [])` to `(1, [])`
  (`diagStar`), its variable `x` of the sort `A`; the statement that it is a representative at the
  fixed typing (`DiagonalAt S A`), as #562's `DisplayAt` is for TS's display map; and its class
  (`diagonal`). Read as a family over `A × A`, it is the identity family of `A`: its fibre over a
  closed value `pair(a, b)` holds the closed values `x` with `pair(x, x) = pair(a, b)`.

**What it states.** Each is a target, proved as `X_holds`.
1. `diagonalMap`: the diagonal, its parts apart, at every sort `A`: typing and membership,
   determinacy, so a representative; its relation `x ↦ pair(x, x)`; and its class is #555's pairing
   `⟨1_A, 1_A⟩` of the identity class with itself, at every proof of the statements that the pairing
   reads, with no `HMGU`.
2. `diagonalNotAdmitted`: at the owner, over every sort signature with a closed value of each sort
   where Result S holds, in the owner's category at every proof of its hypotheses, for every object
   `A` with two distinct closed values `a ≠ b`:
   - the diagonal is not admitted (#562's `Admitted`), and not even carrable;
   - its fibre over the closed value `pair(a, b)` is empty;
   - its reindexing along the point `(a, b) : 1 → A × A` has no cone from any object, so no
     pullback.
3. `identityFamilyTwo`: the instance at `A = 2 = 1 + 1`, with `a = inl ⋆` and `b = inr ⋆`: the
   diagonal's fibres over `(a, a)` and `(b, b)` are `{a}` and `{b}`, so inhabited by `a` and by `b`;
   its fibres over `(a, b)` and `(b, a)` are empty; so the identity family of `2`, read as the
   diagonal, is not admitted, and not carrable.

**Which category and which equality.** The owner's category at `S`, at every proof of its
hypotheses (`arrowQuotientCategoryOf hι hex hA hc hl`), whose objects are the sorts of `S`;
`LocalisedStellar.CategoryData`'s `Carrable`, `NoCone` and `HasPullback`, relative to every object,
and #562's `Admitted`; equalities of classes (`ArrowQuotientHom`); and equalities of relations
between closed terms (`arrowQuotientRel`, `ArrowQuotientHom.rel`).

**Which hypothesis each statement takes.** A closed value of each sort (`d`), for typing,
membership and IC6, as #562's statements take it; Result S (`hs`), for the relation of a class; a
sort oracle and a code of the sorts for `diagonalMap`'s last clause, where #559's lemma on the
pairing's relation takes them; and the statements that the operations on the classes read, at
every proof. No `HMGU`: the existence of composites (`arrowQuotientExecutionsAt`) and of pairings on
the classes (`PairingClassesAt`) are hypotheses, which `HMGU` gives.

**Source contract.**
- The review of #568 (7404350076), item 5: "The two-code family cannot be closed under even its
  own unrestricted dependent sums/products … distinct-point identity requires an empty fibre".
- The review that the user shared on 2026-12-04, not posted on GitHub: "Consequently, the ordinary
  identity family of a discrete two-element type cannot be admitted in this model"; "Establish the
  discrete identity-family obstruction".
- #562's `CaseTyped.FibreComprehension`: `noConeDisjoint` (classes whose relations meet at no
  closed value have no cone from any object), `admittedFibres` (an admitted family is carrable, and
  every fibre of a carrable class over a closed value is inhabited) and `d1Test`, proved in
  `CaseTyped.FibreComprehensionProofs`; and its display map's check (`displayArrow`, `DisplayAt`,
  `displayMap`), which `diagonalMap` follows.
- The diagonal's syntax, `Diag` (`diagStar`, `CaseTyped.Execution`, B22): VTb record 7230968090,
  l. 62, "X∘δ = Diag, whose image of the generic point is pair(w₀, w₀)"; #555's pairing
  (`ArrowQuotientUniversal.pair`) and #559's lemma on its relation.

**What is not claimed.**
- No closure of D1, P3 or C3, and no new regime.
- Nothing about HoTT, and nothing about identity types beyond the sentence above.
- Not that the empty-fibre obstruction excludes #568's natural model of TS's family, or a
  category with families in general: the obstruction is to admitting the diagonal, a family with an
  empty fibre over a closed value.
- Nothing at a signature with an uninhabited sort: the statements take a closed value of each
  sort; nor anything about an object with one closed value.
- That composites or pairings exist with no `HMGU`.

**Reading choices.**
- *The identity family of `A` is read as the diagonal* `A → A × A`, as a display map over `A × A`;
  the review's "distinct-point identity" is its fibre over `pair(a, b)` with `a ≠ b`.
- *The diagonal is written out*, the supplied star `Diag`, not #555's chosen pairing: the star
  needs no existence of pairings, which only `HMGU` gives. #555's pairing `⟨1_A, 1_A⟩` has its class
  at every proof of the statements that the pairing reads (`diagonalMap`, last clause), so the two
  readings give one class with no `HMGU`.
- *The point `(a, b)`* is #562's constant class `const` at `pair(a, b)`, given that it is a
  representative, as #562's points are.
- *The fibres over `(a, a)` and `(b, b)`* are stated as equalities of sets, `{a}` and `{b}`.
- *Statements, not data*: the operations take the statements that they read, as #562's do.
- *`2` is written `1 + 1`* (#562's `twoSort`), a sort of every signature.

**Choice.** By the axiom probe, no `Classical.choice` in `DiagonalAt` and `diagonal`. The targets
mention the owner's category or #555's pairing, whose composition and pairing choose by
`Classical.choose`, and so use it.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`DiagonalAt` and `diagonal` (G1.comp). Targets (generated, lean proved, each by its `X_holds`):
`diagonalMap`, `diagonalNotAdmitted` and `identityFamilyTwo` (G1.comp, given S0.*, S1.syntax and
S1.wire).

**Imports.** `CaseTyped.FibreComprehension`, for #562's `Admitted`, `ConstAt`, `const` and
`twoSort`, and through it the owner (`ArrowQuotientHom`, `arrowQuotientCategoryOf` and the owner's
statements), #555's pairing (`ArrowQuotientUniversal.pair`, `PairingClassesAt`,
`PairingClosureAt`), the supplied diagonal (`diagStar`) and `LocalisedStellar.CategoryData`. No
module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (PairingClassesAt PairingClosureAt)
open FibreComprehension (Admitted ConstAt const twoSort)

namespace IdentityFamilyObstruction

/-! ## The diagonal, written out -/

/-- **The diagonal is a representative `A → A × A`** (support, a statement's shape; ledger
G1.comp): the star `[+(0)(x), −(1)(pair(x, x))]`, the supplied diagonal `Diag` from `(0, [])` to
`(1, [])` (`diagStar`), is a case-defined arrow at the fixed typing, its variable `x` of the sort
`A`. It holds over a signature with a closed value of each sort (`diagonalMap`), as #562's
`DisplayAt` does for TS's display map. No choice. -/
def DiagonalAt (S : SortSignature) (A : CaseSort S.Base) : Prop :=
  CaseArrow (arrowQuotientTyping A (.prod A A)) 0 1 (diagStar (rootSite 0) (rootSite 1))

/-- **The diagonal's class** (support; ledger G1.comp), given that the star is a representative.
Read as a family over `A × A`, the identity family of `A`. No choice. -/
def diagonal {S : SortSignature} {A : CaseSort S.Base} (h : DiagonalAt S A) :
    ArrowQuotientHom A (.prod A A) :=
  ArrowQuotientHom.ofRep ⟨diagStar (rootSite 0) (rootSite 1), h⟩

/-! ## The targets -/

/-- **The statement: the diagonal, its parts apart** (target, proved in
`CaseTyped.IdentityFamilyObstructionProofs`: `diagonalMap_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; #562's check of TS's display map, `displayMap`, which it follows), over every
sort signature with a closed value of each sort, at every sort `A`:
1. *typing and membership*: the star `Diag` is R_c-shaped at `⊢ A^⊥, A × A` and a member of it,
   determinacy neither asked nor given;
2. *determinacy*, apart: it is determinate;
3. *so it is a representative* (`DiagonalAt S A`);
4. *its relation* relates every closed value `x` of `A` to `pair(x, x)`, and nothing else: an
   equality of relations;
5. *its class is #555's pairing `⟨1_A, 1_A⟩`*: with a sort oracle and a code of the sorts, at every
   proof of the statements that the identity class and the pairing read, an equality of classes.
No `HMGU`: the existence of pairings on the classes is a hypothesis of the last clause. -/
def diagonalMap : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ A : CaseSort S.Base,
      (RcShaped (arrowQuotientTyping A (.prod A A)) (arrowPlacement 0 1)
          (diagStar (rootSite 0) (rootSite 1)) ∧
        arrowSequent (arrowQuotientTyping A (.prod A A)) 0 1
          (diagStar (rootSite 0) (rootSite 1))) ∧
      Determinate (arrowLocation (arrowQuotientTyping A (.prod A A)) 0 1) (arrowPlacement 0 1)
        (diagStar (rootSite 0) (rootSite 1)) ∧
      DiagonalAt S A ∧
      (∀ x y, arrowQuotientRel A (.prod A A) (diagStar (rootSite 0) (rootSite 1)) x y ↔
        IsValue S A x ∧ y = pairTerm x x) ∧
      ∀ (_ : SortOracle S) (_ : SortCode S) (hι : arrowQuotientIdentityAt S)
        (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (h : DiagonalAt S A),
        ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientHom.id hι A)
          (ArrowQuotientHom.id hι A) = diagonal h

/-- **The statement: the diagonal of a type with two distinct closed values is not admitted**
(target, proved in `CaseTyped.IdentityFamilyObstructionProofs`: `diagonalNotAdmitted_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #568, 7404350076, item 5:
"distinct-point identity requires an empty fibre"; the review that the user shared on 2026-12-04:
"Establish the discrete identity-family obstruction"), at the owner, over every sort signature with
a closed value of each sort where Result S holds, in the owner's category at every proof of its
hypotheses, for every object `A` with two distinct closed values `a ≠ b`, at every proof that the
diagonal is a representative (`diagonalMap` gives one) and every proof that the point
`(a, b) : 1 → A × A`, the constant at `pair(a, b)`, is one:
1. *the diagonal is not admitted*: no admitted family structure (#562's `Admitted`) on it;
2. *nor carrable*;
3. *its fibre over `pair(a, b)` is empty*: no closed value `x` has `pair(x, x) = pair(a, b)`;
4. *its reindexing along the point `(a, b)` has no cone from any object* (`NoCone`), the point and
   the diagonal's relation meeting at no closed value (#562's `noConeDisjoint`);
5. *so no pullback* along the point, relative to every object.
The obstruction is #562's: an admitted family has inhabited fibres over the closed values
(`admittedFibres`), and every object of this owner has a closed value, so an empty fibre has no
apex. No `HMGU`: the composites are the hypotheses' own. -/
def diagonalNotAdmitted : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
      (A : CaseSort S.Base) (a b : Term signature), IsValue S A a → IsValue S A b → a ≠ b →
      ∀ (h : DiagonalAt S A) (hpt : ConstAt S .one (.prod A A) (pairTerm a b)),
        (Admitted (arrowQuotientCategoryOf hι hex hA hc hl) (diagonal h) → False) ∧
        ¬ (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) (diagonal h) ∧
        (∀ e, ¬ ArrowQuotientHom.rel hs (diagonal h) e (pairTerm a b)) ∧
        (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True) (diagonal h)
          (const hpt) ∧
        ¬ (arrowQuotientCategoryOf hι hex hA hc hl).HasPullback (fun _ => True) (diagonal h)
          (const hpt)

/-- **The statement: the identity family of `2`, read as the diagonal** (target, proved in
`CaseTyped.IdentityFamilyObstructionProofs`: `identityFamilyTwo_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review that the user shared on 2026-12-04: "the ordinary
identity family of a discrete two-element type cannot be admitted in this model"), over every sort
signature with a closed value of each sort where Result S holds, `2` being `1 + 1`, `a = inl ⋆` and
`b = inr ⋆`, at every proof that the diagonal of `2` is a representative (`diagonalMap` gives one):
1. *the fibres over `(a, a)` and `(b, b)`* are `{a}` and `{b}`: inhabited, by `a` and by `b`;
2. *the fibres over `(a, b)` and `(b, a)`* are empty;
3. *so the diagonal is not admitted, and not carrable*, in the owner's category at every proof of
   its hypotheses (`diagonalNotAdmitted` at `2`).
Equalities of relations, and the obstruction. No `HMGU`. -/
def identityFamilyTwo : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (h : DiagonalAt S (twoSort S)),
      (∀ e, ArrowQuotientHom.rel hs (diagonal h) e
          (pairTerm (inlTerm unitTerm) (inlTerm unitTerm)) ↔ e = inlTerm unitTerm) ∧
      (∀ e, ArrowQuotientHom.rel hs (diagonal h) e
          (pairTerm (inrTerm unitTerm) (inrTerm unitTerm)) ↔ e = inrTerm unitTerm) ∧
      (∀ e, ¬ ArrowQuotientHom.rel hs (diagonal h) e
          (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))) ∧
      (∀ e, ¬ ArrowQuotientHom.rel hs (diagonal h) e
          (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
      ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
        (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
        (hl : arrowQuotientClassLawsAt hι hex hA hc),
        (Admitted (arrowQuotientCategoryOf hι hex hA hc hl) (diagonal h) → False) ∧
          ¬ (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) (diagonal h)

end IdentityFamilyObstruction

end TranscendentalSyntax.MLL.CaseTyped
