import Experiments.CaseTyped.Naturals.PMQuadrant
import Experiments.CaseTyped.Naturals.Normalisation
import Experiments.CaseTyped.Naturals.Members

/-!
# R_c⁺ with N: PM, as the functional members

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is a step of P3's fourth proof wave, which the
review of #525 asks (6164060826, item 6: "add an explicit theorem for PM iff existence of a
functional member with the same relation (the existing results imply it) to close the
documentation claim"): one theorem, that the functions of `PM(A, B)` are the relations of the
members of `⊢ A^⊥, B` whose relation is functional.

**What it proves.**
- *A functional member computes a function of PM* (`isPMFunction_of_functionalMember`): the
  relation of a member of `⊢ A^⊥, B`, R_c-admissible or not, whose relation has fibres of at most
  one element, is a function of `PM(A, B)`. The member is R_c-shaped and exhaustive (D1-a at N,
  `arrowMembersRcShapedNat_holds`), so it is `≃_c` to a case-defined arrow with its relation
  (semantic determinacy at N, `semanticDeterminacyNat_holds`, #521), and the relation of a
  case-defined arrow is a function of PM (K2's `image ⊆ PM`, `isPMFunction_of_caseArrow`, by
  Lemma L and the expansion of the finite-sort variables).
- *PM, as the functional members* (`isPMFunction_iff_functionalMember`): a relation is a function
  of `PM(A, B)` iff some member of `⊢ A^⊥, B` with a functional relation has it.
  - (⇒) K2's `PM ⊆ image` (`exists_caseArrow_of_isPMFunction`, the split of a presentation, a
    member by IC6); a case-defined arrow is a member, and its relation is functional
    (`caseArrow_functional_at`, the base's K3 over a signature).
  - (⇐) `isPMFunction_of_functionalMember`, and `IsPMFunction.congr`.
- *So the shapes of PM are shapes of every functional member*: out of `N × N`, a tail on a far
  quadrant (`hasQuadrantTail_of_functionalMember`); out of `N`, A2's shape, which
  `CaseTyped.Naturals.Parity` proves by the same three steps
  (`isUnaryNormalForm_of_functionalMember`).

**Source contract.** IK report §1.5, ll. 299–304, Theorem K2 ("Its image is PM. Image ⊆ PM is
Lemma L. PM ⊆ image holds because a PM presentation is admissible and exhaustive, hence a member
(A1)"); §1.3, ll. 218–219, A3 ("DT's D4 equivalences hold up to ≃_c. The K3 analogue holds:
M_c^N(A, B) = {members satisfying the copy law}/≃_c"); DT report §1.10, l. 324 (the admissible
partner) and l. 331 ("M_c^gen(A,B) = (members satisfying the copy law)/≃_c"); VIK report l. 138
("the K3 analogue … None uses the size of a sort"). Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/DT-final-report.md, reports/VIK-final-report.md). The reviews
of #506 (issuecomment-7339544419, its P1), of #521 (6157090302, item 3: "total functionality iff an
equivalent CaseArrow") and of #525 (6164060826, items 5 and 6: "The image theorem does not use
semantic determinacy directly; that is needed to extend from CaseArrows to functional members").

**What is not claimed.**
- Anything about the members whose relation is not functional: `[x ↦ w]`, `w : N` fresh, is a
  member of `⊢ N^⊥, N` whose relation is no function
  (`CaseTyped.Naturals.NormalisationCalibration`). IK's stronger remark on `⊢ N^⊥, 2`, that every
  member has an eventually constant relation, is not proved.
- That the functional member is unique, or unique up to `≃_c`, as one statement here: two
  R_c-admissible arrows with one relation are `≃_c` (`separationNat`); a functional member is
  `≃_c` to a case-defined arrow (`semanticDeterminacyNat`).
- The copy-law reading of "functional" (the base's `equivC_caseArrow_iff_arrowSequent_copyLaw_at`,
  under `HMGU`): the theorem is on relations.
- A category, a functor, or `M_c^N ≅ PM` as one statement: see `CaseTyped.Naturals.Category`.

**Choices made here.**
- *"A functional member"* is a member whose relation has fibres of at most one element, as
  `parityNoMember`'s proof reads it. Totality is not asked: a member is exhaustive.
- *The typing is a parameter*: the theorem holds at every assignment `κ` and atoms `a`, `b` with
  `κ a = some A` and `κ b = some B`, the left side not reading them.

**Choice.** The three theorems use `Classical.choice`, through D1-a, semantic determinacy and K2's
two clauses, each of which uses IC6.

**Ledger** (plan §4). Scope: naturals. Generated here: `isPMFunction_of_functionalMember`,
`isPMFunction_iff_functionalMember` and `hasQuadrantTail_of_functionalMember` (G3.PM, given S0.*
and S3.N). No target is proved here.

**Imports.** `CaseTyped.Naturals.PMQuadrant`, for the quadrant tail (`HasQuadrantTail`,
`hasQuadrantTail_of_isPMFunction`), and through it `CaseTyped.Naturals.PM` (K2's two clauses,
`IsPMFunction.congr`); `CaseTyped.Naturals.Normalisation`, for semantic determinacy at N
(`semanticDeterminacyNat_holds`), and through it `CaseTyped.DeterminacyCriterion`
(`caseArrow_functional_at`); `CaseTyped.Naturals.Members`, for D1-a at N
(`arrowMembersRcShapedNat_holds`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B : CaseSort natSignature.Base}

/-- **The relation of a functional member of `⊢ A^⊥, B` is a function of `PM(A, B)`** (generated;
ledger G3.PM, given S0.* and S3.N; IK report §1.5, l. 304, with §1.3, A3; the review of #525,
6164060826, item 5: semantic determinacy "is needed to extend from CaseArrows to functional
members"): for every member, R_c-admissible or not, whose relation has fibres of at most one
element. The member is R_c-shaped and exhaustive (D1-a at N), so it is `≃_c` to a case-defined
arrow with its relation (semantic determinacy at N, #521), whose relation is a function of PM
(K2's `image ⊆ PM`). No presentation of the member is read. -/
theorem isPMFunction_of_functionalMember {h : RawConstellation signature} (ha : κ a = some A)
    (hb : κ b = some B) (hmem : arrowSequent κ a b h)
    (hfun : ∀ x y y',
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y' → y = y') :
    IsPMFunction A B (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h) := by
  obtain ⟨hshape, hex⟩ := arrowMembersRcShapedNat_holds κ a b A B ha hb h hmem
  obtain ⟨g, hg, hrel, -⟩ := semanticDeterminacyNat_holds κ a b A B ha hb h hshape hex hfun
  exact (isPMFunction_of_caseArrow ha hb hg).congr hrel

/-- **PM, as the functional members** (generated; ledger G3.PM, given S0.* and S3.N; IK report
§1.5, ll. 299–304, Theorem K2; the review of #525, 6164060826, item 6: "add an explicit theorem for
PM iff existence of a functional member with the same relation (the existing results imply it)"):
a relation is a function of `PM(A, B)` iff it is the relation of some member of `⊢ A^⊥, B` whose
relation has fibres of at most one element.

(⇒) The split of a presentation is a case-defined arrow with the function as its relation (K2's
`PM ⊆ image`, `exists_caseArrow_of_isPMFunction`); a case-defined arrow is a member, and its
relation is functional (`caseArrow_functional_at`).

(⇐) `isPMFunction_of_functionalMember`: D1-a at N, semantic determinacy at N and K2's
`image ⊆ PM`; the property is the relation's (`IsPMFunction.congr`).

So `PM(A, B)` is the set of the relations of the functional members, at every typing of
`⊢ A^⊥, B`; with `separationNat` and semantic determinacy, the classes of the case-defined arrows
are those of the functional members. -/
theorem isPMFunction_iff_functionalMember (ha : κ a = some A) (hb : κ b = some B)
    {R : Term signature → Term signature → Prop} :
    IsPMFunction A B R ↔ ∃ f, arrowSequent κ a b f ∧
      (∀ x y y', ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y') ∧
      ∀ x y, ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        R x y := by
  constructor
  · intro hR
    obtain ⟨f, hf, hrel⟩ := exists_caseArrow_of_isPMFunction ha hb hR
    exact ⟨f, hf.2, (caseArrow_functional_at ha hb hf).2.2, hrel⟩
  · rintro ⟨f, hmem, hfun, hrel⟩
    exact (isPMFunction_of_functionalMember ha hb hmem hfun).congr hrel

/-- **The relation of a functional member of `⊢ (N × N)^⊥, B` has a tail on a far quadrant**
(generated; ledger G3.PM, given S0.* and S3.N; IK report ll. 309–311; the review of #525, item 7):
it is a function of `PM(N × N, B)` (`isPMFunction_of_functionalMember`). The analogue at `N × N` of
`isUnaryNormalForm_of_functionalMember`. -/
theorem hasQuadrantTail_of_functionalMember {h : RawConstellation signature}
    (ha : κ a = some (.prod sortNat sortNat)) (hb : κ b = some B) (hmem : arrowSequent κ a b h)
    (hfun : ∀ x y y',
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y →
      ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h x y' → y = y') :
    HasQuadrantTail B
      (ArrowRel natSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) h) :=
  hasQuadrantTail_of_isPMFunction (isPMFunction_of_functionalMember ha hb hmem hfun)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
