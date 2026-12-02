import Experiments.CaseTyped.Naturals.Sorts
import Experiments.CaseTyped.Behaviours

/-!
# R_c⁺ with N: the operator φ and its presentation `fold = [z, s]` (S3.phi)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries IF's operator of infinite formation for the
naturals extension E-N (plan issuecomment-7284732686, §1.3, the row E-N: "φ = ({P_z} ∪ s(X))^⊥⊥, via
fold = [z, s]; lists over 2"), statement first: the operator, its iteration, and the presentation
`fold` that makes it TFa's generated sum `1 + X`. Definitions only.

**What it defines.**
- *Point behaviours* (IF report ll. 17–19, the lattice `𝔅_τ`): `pointClosure S τ o X`, the terms
  `t ∈ T_τ` whose point `[−o(t)]` is a member of `X^⊥⊥` at `{o : τ}`, `X` a set of points (each a
  term with its sort context, as `theorem2Formula`'s); `IsPointBehaviour`, `X = X^⊥⊥`.
- *φ* (IF report l. 28; IF record 7238256438 §1, "The operator"): `zeroOrSucc X`, the points `z` and
  `s(t)` for `t ∈ X`, and `phi o X = ({P_z} ∪ s(X))^⊥⊥` at `{o : N}`; its iterates `phiIter`, from
  any seed, so `phiIter o ∅ n = φⁿ(∅)` and `phiIter o genericSeed n = φⁿ({v})`.
- *The presentation `fold = [z, s]`* (IF report l. 29, ll. 196–199): `FoldsTo u t`, the term map
  `inl(_) ↦ z`, `inr(t) ↦ s(t)` and `w ↦ y` from `T_{1+N}` to `T_N`; `inlOrInr X`, the points
  `inl(T_1) ∪ inr(X)` of TFa's sum `1 + X`; and, as arrows, IK's `[z, s]` (`foldArrow`) and its
  inverse `u` (`unfoldArrow`) (IK report l. 89, l. 336).
- *Lists over 2* (IF report ll. 331–334): `nilOrCons X`, the points `nil` and `cons(a, l)` for
  `a ∈ T_2` and `l ∈ X`, `phiList o X = ({nil} ∪ cons(T_2, X))^⊥⊥` at `{o : L2}`, and its iterates.

**Source contract.** The P3 reports and records, read-only in the Gate 0 notes
(reports/IF-final-report.md, reports/VIF-final-report.md, reports/IK-final-report.md; evidence
branch `research/c3-judgment-evidence` at 934b2761), and the records 7238256438 (IF) and 7238905935
(VIF):
- φ: IF report l. 28, "φ(X) := ({P_z} ∪ s(X))^⊥⊥"; l. 29, "φ is TFa's generated sum 1 + X,
  transported along fold = [z, s]. Fold preserves instance sets and realisable sets"; l. 31,
  "Supplied, as the finite sorts' constructors were: the sort, z, s, sorted constructors, Z2, and
  the presentation fold"; IF record §1, "The operator";
- fold: IF report ll. 196–198, "fold = [z, s] : T_{1+N} → T_N sends inl ⋆ and inl(x : 1) to z,
  inr(t) to s(t), and w to y … So fold transports point behaviours: φ(X) = fold((inl T_1 ∪ inr
  X)^⊥⊥), up to ≃_c"; VIF report ll. 95, "Fold. It is a bijection on closed values: inl ⋆ ↦ 0 and
  inr(c) ↦ c + 1";
- the lattice and the seeds: IF report ll. 17–19, "𝔅_τ = {X ⊆ T_τ : X = X^⊥⊥}, with points taken up
  to renaming"; the IF report's table, ll. 470–471, which lists "the presentations fold and fold_L,
  which make φ '1 + X'" as supplied and "the lattice 𝔅_N … the seeds of chains, such as {v}" as
  choices;
- `[z, s]` and `u`: IK report l. 89, "[z, s] : 1 + N → N is an isomorphism. Its inverse is
  u = [0 ↦ inl ⋆ | s(x) ↦ inr x]", and l. 336, "[z, s] = [inl(w) ↦ 0 | inr(x) ↦ s(x)]"; supplied
  among IK's constructions, l. 484;
- lists: IF report l. 331, "φ_L(X) = ({nil} ∪ cons(T_2, X))^⊥⊥";
- the synthesis's supplied bullet, 7240184179 §4, l. 81: "φ as 1 + X".

**Choices made here, where the sources leave them open.**
- *Points as terms with their contexts.* A set of points is a predicate on (sort context, term), as
  in the base's `theorem2Formula`, and `pointClosure` returns the terms of `T_τ` whose point is a
  member of the closure, under every context that types them. "Up to renaming" (IF report l. 18)
  is then automatic: a renamed point has the same verdicts.
- *`fold` as a relation on terms.* It is not injective (`inl ⋆` and `inl(x : 1)` both go to `z`),
  and IF identifies φ with `1 + X` only up to `≃_c`, that is, by instance sets; a relation states
  that without choosing an image.
- *`fold_L`.* IF supplies it too (IF report l. 437), "only to identify φ and φ_L with TFa's sum and
  product". No target here states that identification for lists, so `fold_L` is not defined; `φ_L`
  is.
- *Sites.* φ acts at one case-typed site `o` of sort `N`, IF's `L = {ℓ}` (IF report l. 15).

**What is not claimed.** Anything about φ's values, its continuity, its fixed points or its
iterates: these are the targets `phiFormula`, `phiContinuous`, `kleeneStages`, `kleeneClosure`,
`kleeneUniquePrefixedPoint`, `kleeneFromGeneric` and `phiFoldTransport`
(`CaseTyped.Naturals.Targets`). Nor that `[z, s]` and `u` are arrows or inverse: the target
`foldIsIso`.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Supplied here: S3.phi (`zeroOrSucc`, `phi`, `FoldsTo`,
`inlOrInr`, `foldArrow`, `unfoldArrow`, `nilOrCons`, `phiList`; IF report ll. 28–31, 196–199, 331;
IK report l. 89, l. 336). Support: `pointClosure`, `IsPointBehaviour`, `genericSeed`, `phiIter` and
`phiListIter` (S3.phi; the lattice, the seeds and the iteration, IF's choices, IF report l. 471).
Generated here: nothing.

**Imports.** `CaseTyped.Naturals.Sorts`, for N, L2 and their terms; `CaseTyped.Behaviours`, for the
negations by role (`membersOf`, `testsOf`), the points of a set (`pointsOf`) and the locations.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Point behaviours (IF's lattice `𝔅_τ`) -/

/-- **The closure `X^⊥⊥` of a set of points of `τ`, at `{o : τ}`** (support; ledger S3.phi; IF
report ll. 17–19): the terms `t ∈ T_τ`, under `Γ`, whose point `[−o(t)]` is a member of the
biorthogonal of `X`'s points, in the typed universe, by the pole (as in `theorem2Formula`). -/
def pointClosure (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite)
    (X : SortCtx S → Term signature → Prop) : SortCtx S → Term signature → Prop :=
  fun Γ t => InT S Γ τ t ∧
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t)

/-- **`X` is a point behaviour of `τ`**, `X = X^⊥⊥` (support; ledger S3.phi; IF report l. 17,
"𝔅_τ = {X ⊆ T_τ : X = X^⊥⊥}"), a member of IF's lattice at `{o : τ}`. -/
def IsPointBehaviour (S : SortSignature) (τ : CaseSort S.Base) (o : StableSite)
    (X : SortCtx S → Term signature → Prop) : Prop :=
  ∀ Γ t, X Γ t ↔ pointClosure S τ o X Γ t

/-! ## φ and its iterates (IF's F1) -/

/-- **`{P_z} ∪ s(X)`** (ledger S3.phi; IF report l. 28): the points `z` and `s(t)`, `t ∈ X`, the
latter with `t`'s context. -/
def zeroOrSucc (X : SortCtx natSignature → Term signature → Prop) :
    SortCtx natSignature → Term signature → Prop :=
  fun Γ t => t = zeroTerm ∨ ∃ t', X Γ t' ∧ t = succTerm t'

/-- **IF's operator `φ(X) = ({P_z} ∪ s(X))^⊥⊥`** at `{o : N}` (supplied; ledger S3.phi; IF report
l. 28; IF record 7238256438 §1, "The operator"). -/
def phi (o : StableSite) (X : SortCtx natSignature → Term signature → Prop) :
    SortCtx natSignature → Term signature → Prop :=
  pointClosure natSignature sortNat o (zeroOrSucc X)

/-- **The iterates `φⁿ(X)`** (support; ledger S3.phi; IF report ll. 211–214), from the seed `X`. -/
def phiIter (o : StableSite) (X : SortCtx natSignature → Term signature → Prop) :
    Nat → SortCtx natSignature → Term signature → Prop
  | 0 => X
  | n + 1 => phi o (phiIter o X n)

/-- **The generic seed `{v}`** (support; ledger S3.phi; IF report l. 46 and ll. 243–245, a choice of
seed, l. 471): the generic point, a variable of sort `N`. -/
def genericSeed : SortCtx natSignature → Term signature → Prop :=
  fun Γ t => ∃ y, t = .var y ∧ Γ y = some sortNat

/-! ## The presentation `fold = [z, s]` -/

/-- **`fold` sends `u` to `t`** (supplied; ledger S3.phi; IF report ll. 196–197, "fold = [z, s] :
T_{1+N} → T_N sends inl ⋆ and inl(x : 1) to z, inr(t) to s(t), and w to y"): `inl(_) ↦ z`,
`inr(v) ↦ s(v)`, and a variable to itself, with its sort changed from `1 + N` to `N`. On closed
values it is the bijection `inl ⋆ ↦ 0`, `inr(n) ↦ n + 1` (VIF report l. 95). -/
def FoldsTo (u t : Term signature) : Prop :=
  (∃ v, u = inlTerm v ∧ t = zeroTerm) ∨ (∃ v, u = inrTerm v ∧ t = succTerm v) ∨
    ∃ x, u = .var x ∧ t = .var x

/-- **`inl(T_1) ∪ inr(X)`** (supplied; ledger S3.phi; IF report l. 198): the points of TFa's
generated sum `1 + X`, whose closure at `{o : 1 + N}` `fold` sends to `φ(X)`. -/
def inlOrInr (X : SortCtx natSignature → Term signature → Prop) :
    SortCtx natSignature → Term signature → Prop :=
  fun Γ u => (∃ a, InT natSignature Γ .one a ∧ u = inlTerm a) ∨ ∃ t, X Γ t ∧ u = inrTerm t

/-- **IK's `[z, s] : 1 + N → N`**, from `i` to `o`, `[inl(w) ↦ 0 | inr(x) ↦ s(x)]` (supplied; ledger
S3.phi; IK report l. 336): `fold` as an arrow. -/
def foldArrow (i o : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true i (inlTerm X),
      LocalisedStellar.siteRay false o zeroTerm],
      listStar [LocalisedStellar.siteRay true i (inrTerm X),
        LocalisedStellar.siteRay false o (succTerm X)]]

/-- **IK's `u : N → 1 + N`**, from `i` to `o`, `[0 ↦ inl ⋆ | s(x) ↦ inr x]` (supplied; ledger
S3.phi; IK report l. 89): the inverse of `[z, s]` that IK writes down. -/
def unfoldArrow (i o : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [listStar [LocalisedStellar.siteRay true i zeroTerm,
        LocalisedStellar.siteRay false o (inlTerm unitTerm)],
      listStar [LocalisedStellar.siteRay true i (succTerm X),
        LocalisedStellar.siteRay false o (inrTerm X)]]

/-! ## Lists over 2 (IF's F5) -/

/-- **`{nil} ∪ cons(T_2, X)`** (ledger S3.phi; IF report l. 331): the points `nil` and `cons(a, l)`,
`a ∈ T_2` and `l ∈ X`, sharing `l`'s context. -/
def nilOrCons (X : SortCtx listTwoSignature → Term signature → Prop) :
    SortCtx listTwoSignature → Term signature → Prop :=
  fun Γ t => t = nilTerm ∨ ∃ a l, InT listTwoSignature Γ sortTwo a ∧ X Γ l ∧ t = consTerm a l

/-- **IF's operator `φ_L(X) = ({nil} ∪ cons(T_2, X))^⊥⊥`** at `{o : L2}` (supplied; ledger S3.phi;
IF report l. 331). -/
def phiList (o : StableSite) (X : SortCtx listTwoSignature → Term signature → Prop) :
    SortCtx listTwoSignature → Term signature → Prop :=
  pointClosure listTwoSignature sortList o (nilOrCons X)

/-- **The iterates `φ_Lⁿ(X)`** (support; ledger S3.phi; IF report ll. 331–334), from the seed `X`.
-/ def phiListIter (o : StableSite) (X : SortCtx listTwoSignature → Term signature → Prop) :
    Nat → SortCtx listTwoSignature → Term signature → Prop
  | 0 => X
  | n + 1 => phiList o (phiListIter o X n)

end TranscendentalSyntax.MLL.CaseTyped.Naturals
