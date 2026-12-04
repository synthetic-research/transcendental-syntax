import Experiments.CaseTyped.ArrowQuotientDistributive

/-!
# R_c⁺: the empty-fibre obstruction, and a nonconstant family with its pullbacks, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the D1 test
that the review of #559 sets (6178183346, item 4: "A precise next D1 test is whether the fibre of
`inl:1→2` reindexed along `inr:1→2` is admitted and representable: it would force this missing
pullback"; item 6: "a genuine nonconstant family + reindexing/comprehension test, including the
empty-fibre obstruction"). The owner is `CaseTyped.ArrowQuotient`'s: the `≃_c`-classes of the
case-defined arrows at the fixed typing over a sort signature `S`, composition by execution, with
#555's terminal object, binary coproducts and binary products and #559's distributivity. It is one
typed category built from interaction, not the unique or a logically prior calculus. Statement
first: this module holds the definitions and every target as a `def … : Prop`, **with no proof but
those a definition needs**. The statements were committed before any proof; the eleven targets are
now proved, each in full, in `CaseTyped.FibreComprehensionProofs`, and calibrated in
`CaseTyped.FibreComprehensionCalibration`.

**What it defines.**
- *An admitted family* (`Admitted`), in any `LocalisedStellar.CategoryData`: a display map with a
  chosen pullback along every arrow into its base, each with the explicit universal property
  relative to every object. `Carrable` is its propositional shadow: pullbacks exist, unchosen.
- *Constant arrows on the classes* (`ConstAt`, `const`): the class of `[+i(x), −o(v)]`, given that
  it is a representative. The constants out of `1` are the points of a sort.
- *TS's family* (TS record 7229504670, §1): the base `B = 1 + 1` (`twoSort`), the total space
  `E = (1 + 1) + 1` (`totalSort`), built by `+`, and the display map `p = [const_a, const_b]`,
  `a = inl ⋆` and `b = inr ⋆`, written out as the copairing of two constant arrows
  (`displayArrow`), with its relation (`displayRel`), the statement that it is a representative
  (`DisplayAt`) and its class (`display`). Its fibres are `A(a) = 1 + 1` and `A(b) = 1`.
- *Its pullbacks, by TS's construction* (Theorem 3), along the identity of `B`, the two points
  `1 → B` and `p` itself: the objects `E`, `1 + 1`, `1` and `(1 + 1) × (1 + 1) + 1 × 1`
  (`kernelSort`), the sums over the pieces of the products of each piece's variable sorts; the legs
  read off the pieces (`kernelLeft`, `kernelRight`, the injections and the arrows into `1`); and
  the decoders `r : Δ × E → P` through which the mediators go (`decoderId`, `retract`, `decoderA`,
  `decoderB`, `decoderKernel`).
- *What a pullback by a decoder is* (`PullbackByDecoder`): the square commutes; for every cone
  `(u, v)` from every object, `r ∘ ⟨v, u⟩` is a mediator; and mediators are unique. And *TS's key
  lemma on the apex's values* (`ApexValues`): through the legs, the closed values of the apex are
  one to one the pairs `(δ, e)` of closed values with `σ δ = p e`.
- *TS's recogniser* `D = [pair(z, z) ↦ ⋆]` (`recogniser`), supplied, and *the joint relation* of
  `σ × q` (`JointRel`), the relation of TS's joint split.

**What it states.** Each is a target, proved as `X_holds`.
1. *The empty-fibre obstruction, at the owner over any sort signature with a closed value of each
   sort.*
   - `noConeDisjoint`: classes `σ : B → A` and `q : E → A` whose relations meet at no closed value
     have no cone from any object, so no pullback. #559's `noCone_injections` is the instance
     `σ = ι₂`, `q = ι₁`.
   - `admittedFibres`: an admitted family is carrable, and every fibre of a carrable class over a
     closed value is inhabited, by the pullback along the point of that value.
   - `d1Test`: `ι₁ : 1 → 2`, read as the family over `2` whose fibres are `1` and empty, is neither
     carrable nor admitted, and its reindexing along `ι₂` is not representable: no cone from any
     object, no pullback, and no object whose arrows map into the cones.
2. *TS's family at the generated types, in the owner's category over any sort signature.*
   - `displayMap`: `p` is R_c-shaped and a member, determinate apart, so a representative, with the
     relation `displayRel`; its class is #555's copairing of the two constant classes.
   - `displayFibres`: its fibres over `a` and `b` are `inl(V_{1+1})` and `{inr ⋆}`, so every fibre
     over a closed value is inhabited, as `admittedFibres` asks; and the two fibres' objects are not
     isomorphic, `1 + 1 ≇ 1`: the family is not constant.
   - `pullbackAlongIdentity`, `pullbackAlongPoints`, `kernelPair`: along the identity, the two
     points and `p` itself, TS's apex and legs satisfy the key lemma on values, are a pullback by
     their decoder, and are a pullback cone in the owner's category relative to every object.
   - `pullbacksHMGU`: with principal unifiers, the four are pullbacks in
     `arrowQuotientCategory O K hd hMGU`.
   - `recogniserSupplied`: `D` is a per-star arrow, R_c-shaped and determinate, relating
     `pair(w, w)` to `⋆` and nothing else; at a sort with two distinct values it is no member, so
     not a case-defined arrow: a supplied recogniser.
   - `pieces`: for every joint split `J` of `σ` and `q`, every execution of the cut of `J` against
     `D` is a per-star arrow relating `pair(δ, x)` to `⋆` exactly when `σ δ = q x`, its occurrences
     one to one the solvable pairs of `J`'s and `D`'s stars; one exists with `HMGU`; and the class
     `⟨σ ∘ π₁, q ∘ π₂⟩` has the joint relation, so its representatives are joint splits.

**Which category and which equality.** The owner's category at `S`, at every proof of its
hypotheses (`arrowQuotientCategoryOf hι hex hA hc hl`), or `arrowQuotientCategory O K hd hMGU` with
`HMGU`; `LocalisedStellar.CategoryData`'s `Cone`, `IsPullback`, `HasPullback`, `Carrable`,
`NoCone` and `IsIso`, relative to every object, whose equations are of classes; equalities of
classes (`ArrowQuotientHom`); and equalities of relations between closed terms (`arrowQuotientRel`,
`ArrowQuotientHom.rel`).

**Which hypothesis each statement takes.** A closed value of each sort (`d`), for typing,
membership and IC6; Result S (`hs`), for the relation of a class, which a sort oracle gives; a sort
oracle and a code of the sorts where #555's and #559's lemmas take them; and the statements that
the operations on the classes read, at every proof. `HMGU` is a hypothesis of `pullbacksHMGU` and
of `pieces`' existence clause only: elsewhere the existence of composites
(`arrowQuotientExecutionsAt`) and of pairings on the classes (`PairingClassesAt`) are hypotheses,
which `HMGU` gives. #558's class-level existence is not substituted for them.

**Source contract.** The review of #559 (6178183346), items 4 and 6, quoted above, and its item 4's
wording: "The immediate obstruction is to full extensional comprehensions/equality predicates that
must include the empty fibre, not to CwFs in general (constant families already give a possible
restricted regime)". The review of #555 (6176968952): "not an indiscriminate proliferation of
categorical wrappers"; "do not claim all CwFs require all pullbacks". TS's record (7229504670),
§1: "B = 1+1, A(a) = 1+1 and A(b) = 1, with E = A(a) + A(b) = (1+1)+1, built by +"; "p =
[const_a, const_b] is the copairing"; Theorem 3, "For exhaustive σ and q, the pieces are the guards
of the executed cut D∘(σ×q). D = [pair(z, z) ↦ ⋆] recognises the diagonal by variable sharing, and
σ×q is the joint split"; "P is the sum, over the pieces, of the products of each piece's variable
sorts. The legs are read off the pieces as case-defined arrows"; "The mediator is the executed
r°∘⟨τ, u⟩. It is total exactly on cones"; "The key lemma … For closed d, x: σ̄(d) = q̄(x) iff
pair(d, x) is an instance of a piece, and then of a unique piece, with a unique instance";
"Along id_B, P is E itself, with legs p and η_E"; "TS covers all the listed cases, the kernel pair
of p". VTs's record (7230621504), §2, items 7 and 9: "P_σ is one deterministic rule on
presentations. Only the pieces come from execution"; "Supplied but not listed by TS: D = [pair(z,
z) ↦ ⋆], the joint split σ×q, the wiring K, and determinacy". SA's record (7228541421), D1:
"Σ_{b:B} A(b) = A(â) + A(b̂), built by +". B3's records (7225524588, 7225925637), as calibration in
another regime: only constant or propositional families arise there, and a formal empty object adds
only propositional ones. Dybjer, *Internal Type Theory*, §2.1, and Cockett–Lack (2001), §§1 and 4,
as the review of #559 cites them: calibration and extension targets, not imported theorems.

**What is not claimed.**
- *No category with families, natural model or dependent type theory* in general: one family, its
  pullbacks along four arrows, and the obstruction. The obstruction is to full extensional
  comprehension and equality predicates that must include the empty fibre, not to categories with
  families in general: constant families already give a possible restricted regime, and Dybjer's
  §2.1 asks chosen families, substitution and context comprehension, not all pullbacks.
- *Not uniformity in `σ`* (TS's Theorem 3 for every `σ`), and not stable comprehension (Theorem
  4): the pullbacks are along the four arrows listed.
- *Not that `D` or the joint split is generated*: both are supplied (VTs §2, item 9); only the
  pieces come from execution.
- *Nothing at a signature with an uninhabited sort*: the statements take a closed value of each
  sort. The obstruction says what an empty fibre would need; it adds no empty sort.
- *That composites or pairings exist with no `HMGU`*; nothing about HoTT, identity types or
  univalence; no closure of C3 or B1.5; no new regime.

**Reading choices.**
- *An admitted family is data* (`Admitted`, a structure): "a chosen pullback along every arrow". The
  obstruction is stated for the weaker `Carrable`, which an admitted family gives, and so for both.
- *Not representable* is read as: the presheaf of cones over `ι₁` and `ι₂`, the reindexed family's
  sections, has no element at any stage, while every representable presheaf has one at its own
  object; so no object's arrows even map into the cones, let alone bijectively.
- *The mediator* is TS's `r°∘⟨τ, u⟩` with `r` made total: TS's `r°` is partial, defined on the
  pieces; here `r` is a case-defined arrow, its value off the pullback set fixed at a closed value
  of the apex, which every apex has. On cones the two agree. The pairing is `⟨v, u⟩`, `Δ` first, as
  TS's pieces `pair(π_k, χ_l)` put `σ`'s guard first.
- *The points are constant arrows* `[+i(x), −o(c)] : 1 → B`, TS's full ground split of a point up
  to `≃_c`; their pullbacks are TS's fibres `1 + 1` and `1`.
- *The kernel pair's legs* are `kernelRight = [ι₁ ∘ π₂, ι₂ ∘ π₂]` into `p`'s domain and
  `kernelLeft = [ι₁ ∘ π₁, ι₂ ∘ π₁]` into `σ`'s: the cone's `fst` and `snd`.
- *Statements, not data*: the operations take the statements that they read, as #555's and #559's.
- *`2` is written `1 + 1`*, a sort of every signature.

**Choice.** By the axiom probe, no `Classical.choice` in `Admitted` and its fields, `ConstAt`,
`const`, `twoSort`, `totalSort`, `kernelSort`, `displayArrow`, `displayRel`, `DisplayAt`, `display`,
`recogniser`, `ApexValues`, `JointRel`, `retract`, `decoderId`, `decoderB` and the targets
`displayMap` and `recogniserSupplied`, which mention no composite. `kernelLeft`, `kernelRight`,
`decoderA`, `decoderKernel` and `PullbackByDecoder` read the owner's composition, and
`decoderKernel` and `PullbackByDecoder` #555's pairing, which choose by `Classical.choose`; the
other nine targets mention the owner's composition or category, or `CompositeExecution`.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`Admitted` (G1.comp); `ConstAt`, `const`, `twoSort`, `totalSort`, `kernelSort`, `DisplayAt`,
`display` and `displayRel` (G1.comp); `displayArrow` (G1.comp, given S0.* and S1.syntax);
`ApexValues` and `JointRel` (G1.comp); `retract`, `decoderId`, `decoderB`, `kernelLeft` and
`kernelRight` (G1.comp, given S0.*, S1.syntax and S1.wire); `decoderA`, `decoderKernel` and
`PullbackByDecoder` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU, the existence of pairings
on the classes being their hypothesis, as #555's `pair`'s row). Supplied: `recogniser`
(S1.syntax; VTs §2, item 9). Targets (generated, lean target until their proofs): `noConeDisjoint`,
`admittedFibres` and `d1Test` (G1.comp, given S0.*, S1.syntax and S1.wire); `displayMap` and
`displayFibres` (G1.comp, given S0.* and S1.syntax; `displayFibres` with S1.wire, its last clause
composing); `pullbackAlongIdentity`, `pullbackAlongPoints` and `kernelPair` (G1.comp, given S0.*,
S1.syntax and S1.wire); `pullbacksHMGU` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`recogniserSupplied` (G1.comp, given S0.* and S1.syntax); `pieces` (G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU, `HMGU` for its existence clause only).

**Imports.** `CaseTyped.ArrowQuotientDistributive`, for #559's `undist` and `UndistAt`, and through
it #555's operations (`CaseTyped.ArrowQuotientUniversal`: `toUnit`, `inl`, `inr`, `fst`, `snd`,
`copair`, `pair` and what they read), the owner (`CaseTyped.ArrowQuotientProofs`:
`arrowQuotientCategory`), `LocalisedStellar.CategoryData` with its cones and pullbacks, the constant
arrows (`CaseTyped.ConstantArrowsAt`: `CoproductContexts.constArrow`), the copairing
(`CaseTyped.Coproducts`: `copairing`), the one-star arrows (`CaseTyped.HubChains`: `twoRayStar`),
the per-star arrows (`CaseTyped.ArrowPlacement`: `PerStarArrow`) and the composites
(`CaseTyped.Composition`, `CaseTyped.Targets`: `SolvablePair`, `CompositeExecution`). No module of
an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (ToUnitAt InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)
open ArrowQuotientDistributive (UndistAt)

namespace FibreComprehension

/-! ## Admitted families, in any category -/

/-- **An admitted family over `Γ`, in a category given as data** (support; ledger G1.comp; the
review of #559, 6178183346, item 4: "Compare the alternative of separately admitted display
maps/refinement objects with explicit universal property"; the brief's reading of "admitted"): a
display map `p : E → Γ` with, for every arrow `σ : Δ → Γ`, a chosen object `apex σ`, a chosen cone
over `p` and `σ` from it, and the explicit universal property of that cone relative to every
object (`IsPullback (fun _ => True)`). The chosen data are the reindexings of the family; the
propositional shadow, that pullbacks exist, is `LocalisedStellar.CategoryData.Carrable`. Generic:
the owner's category is one instance. No choice. -/
structure Admitted (𝒞 : LocalisedStellar.CategoryData) {E Γ : 𝒞.Obj} (p : 𝒞.Hom E Γ) where
  /-- The chosen apex of the reindexing along `σ`. -/
  apex : {Δ : 𝒞.Obj} → 𝒞.Hom Δ Γ → 𝒞.Obj
  /-- The chosen cone over `p` and `σ`, from the apex. -/
  cone : {Δ : 𝒞.Obj} → (σ : 𝒞.Hom Δ Γ) → 𝒞.Cone p σ (apex σ)
  /-- Its universal property, relative to every object. -/
  isPullback : ∀ {Δ : 𝒞.Obj} (σ : 𝒞.Hom Δ Γ), 𝒞.IsPullback (fun _ => True) (cone σ)

/-! ## Constant arrows on the classes -/

section Constants

variable {S : SortSignature}

/-- **The constant arrow at `v` is a representative `A → B`** (support, a statement's shape; ledger
G1.comp): `CoproductContexts.constArrow v = [+(0)(x), −(1)(v)]` is a case-defined arrow at the fixed
typing. It holds for a closed value `v` of `B` over a signature with a closed value of each sort
(`CoproductContexts.caseArrow_constArrow_at`). No choice. -/
def ConstAt (S : SortSignature) (A B : CaseSort S.Base) (v : Term signature) : Prop :=
  CaseArrow (arrowQuotientTyping A B) 0 1 (CoproductContexts.constArrow v)

/-- **The class of the constant arrow at `v`** (support; ledger G1.comp; IK report l. 335, "const
a"), given that it is a representative. Out of `1`, the point of `v`. No choice. -/
def const {A B : CaseSort S.Base} {v : Term signature} (h : ConstAt S A B v) :
    ArrowQuotientHom A B :=
  ArrowQuotientHom.ofRep ⟨CoproductContexts.constArrow v, h⟩

end Constants

/-! ## TS's family: the sorts and the display map -/

/-- **`B = 1 + 1`, TS's base, and `A(a)`, the fibre over `a`** (support; ledger G1.comp; TS record
7229504670, §1, "B = 1+1, A(a) = 1+1 and A(b) = 1"): a sort of every signature. No choice. -/
abbrev twoSort (S : SortSignature) : CaseSort S.Base := .sum .one .one

/-- **`E = (1 + 1) + 1`, TS's total space, built by `+`** (support; ledger G1.comp; TS record
7229504670, §1, "E = A(a) + A(b) = (1+1)+1, built by +"; SA record 7228541421, D1, "Σ_{b:B} A(b) =
A(â) + A(b̂), built by +"). No choice. -/
abbrev totalSort (S : SortSignature) : CaseSort S.Base := .sum (twoSort S) .one

/-- **`(1 + 1) × (1 + 1) + 1 × 1`, the kernel pair's apex** (support; ledger G1.comp; TS record
7229504670, §1, "P is the sum, over the pieces, of the products of each piece's variable sorts"):
the pieces of `D ∘ (p × p)` are `pair(inl y, inl y')`, with `y, y' : 1 + 1`, and
`pair(inr w, inr w')`, with `w, w' : 1`. No choice. -/
abbrev kernelSort (S : SortSignature) : CaseSort S.Base :=
  .sum (.prod (twoSort S) (twoSort S)) (.prod .one .one)

/-- **TS's display map `p = [const_a, const_b]`, written out** (support; ledger G1.comp, given S0.*
and S1.syntax; TS record 7229504670, §1, "p = [const_a, const_b] is the copairing"): the copairing
(`copairing`) of the constant arrows at `a = inl ⋆` and at `b = inr ⋆`, its two stars
`[+i(inl x), −o(inl ⋆)]` and `[+i(inr x), −o(inr ⋆)]`. No unifier and no choice. -/
def displayArrow : RawConstellation signature :=
  copairing (rootSite 0) (CoproductContexts.constArrow (inlTerm unitTerm))
    (CoproductContexts.constArrow (inrTerm unitTerm))

/-- **The relation of `p`** (support; ledger G1.comp): `inl u ↦ a` for the closed values `u` of
`1 + 1`, and `inr ⋆ ↦ b`, and nothing else. No choice. -/
def displayRel (S : SortSignature) (x y : Term signature) : Prop :=
  (∃ u, IsValue S (twoSort S) u ∧ x = inlTerm u ∧ y = inlTerm unitTerm) ∨
    (x = inrTerm unitTerm ∧ y = inrTerm unitTerm)

/-- **`p` is a representative `E → B`** (support, a statement's shape; ledger G1.comp): a
case-defined arrow at the fixed typing. It holds over a signature with a closed value of each sort
(`displayMap`). No choice. -/
def DisplayAt (S : SortSignature) : Prop :=
  CaseArrow (arrowQuotientTyping (totalSort S) (twoSort S)) 0 1 displayArrow

/-- **The class of `p`** (support; ledger G1.comp), given that it is a representative. No
choice. -/
def display {S : SortSignature} (hp : DisplayAt S) : ArrowQuotientHom (totalSort S) (twoSort S) :=
  ArrowQuotientHom.ofRep ⟨displayArrow, hp⟩

/-! ## What a pullback by a decoder is, and TS's key lemma on values -/

section Pullbacks

variable {S : SortSignature}

/-- **TS's key lemma, on the apex's closed values** (support; ledger G1.comp; TS record 7229504670,
§1: "For closed d, x: σ̄(d) = q̄(x) iff pair(d, x) is an instance of a piece, and then of a unique
piece, with a unique instance"): where Result S holds, for a cospan `p : E → Γ`, `σ : Δ → Γ` and
legs `f₁ : P → E`, `f₂ : P → Δ`,
1. the legs send each closed value of `P` to a pair `(e, δ)` with `p e = σ δ`;
2. every such pair is reached;
3. by one closed value of `P` only.
A summand of `P` is a piece, and a value in it an instance of the piece. Equalities of relations
between closed terms. No choice. -/
def ApexValues (hs : arrowQuotientSeparationAt S) {E Γ Δ P : CaseSort S.Base}
    (p : ArrowQuotientHom E Γ) (σ : ArrowQuotientHom Δ Γ) (f₁ : ArrowQuotientHom P E)
    (f₂ : ArrowQuotientHom P Δ) : Prop :=
  (∀ x e δ, ArrowQuotientHom.rel hs f₁ x e → ArrowQuotientHom.rel hs f₂ x δ →
      ∃ z, ArrowQuotientHom.rel hs p e z ∧ ArrowQuotientHom.rel hs σ δ z) ∧
    (∀ e δ z, ArrowQuotientHom.rel hs p e z → ArrowQuotientHom.rel hs σ δ z →
      ∃ x, ArrowQuotientHom.rel hs f₁ x e ∧ ArrowQuotientHom.rel hs f₂ x δ) ∧
    ∀ x x' e δ, ArrowQuotientHom.rel hs f₁ x e → ArrowQuotientHom.rel hs f₂ x δ →
      ArrowQuotientHom.rel hs f₁ x' e → ArrowQuotientHom.rel hs f₂ x' δ → x = x'

/-- **`(f₁, f₂)` is a pullback of `p` along `σ` by the decoder `r`** (support; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU, the existence of pairings on the classes being its hypothesis;
TS record 7229504670, §1, "The square commutes on the nose"; "The mediator is the executed
r°∘⟨τ, u⟩"; "Uniqueness follows from separation"), in the owner's composition, `f` first:
1. *the square*: `p ∘ f₁ = σ ∘ f₂`;
2. *the mediator*: for every cone `(u : D → E, v : D → Δ)` from every sort `D`, with
   `p ∘ u = σ ∘ v`, the class `r ∘ ⟨v, u⟩ : D → P` composes with the legs to `u` and `v`;
3. *uniqueness*: two classes `D → P` with the same composites with both legs are equal.
Equalities of classes. The decoder `r : Δ × E → P` is TS's `r°`, total. -/
def PullbackByDecoder (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    {E Γ Δ P : CaseSort S.Base} (p : ArrowQuotientHom E Γ) (σ : ArrowQuotientHom Δ Γ)
    (f₁ : ArrowQuotientHom P E) (f₂ : ArrowQuotientHom P Δ)
    (r : ArrowQuotientHom (.prod Δ E) P) : Prop :=
  ArrowQuotientHom.comp hex hA hc f₁ p = ArrowQuotientHom.comp hex hA hc f₂ σ ∧
    (∀ (D : CaseSort S.Base) (u : ArrowQuotientHom D E) (v : ArrowQuotientHom D Δ),
      ArrowQuotientHom.comp hex hA hc u p = ArrowQuotientHom.comp hex hA hc v σ →
        ArrowQuotientHom.comp hex hA hc
            (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.pair hpc hpk v u) r) f₁ = u ∧
          ArrowQuotientHom.comp hex hA hc
            (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.pair hpc hpk v u) r) f₂ = v) ∧
    ∀ (D : CaseSort S.Base) (m m' : ArrowQuotientHom D P),
      ArrowQuotientHom.comp hex hA hc m f₁ = ArrowQuotientHom.comp hex hA hc m' f₁ →
      ArrowQuotientHom.comp hex hA hc m f₂ = ArrowQuotientHom.comp hex hA hc m' f₂ → m = m'

end Pullbacks

/-! ## TS's legs and decoders -/

section Decoders

variable {S : SortSignature}

/-- **The decoder along the identity, `π₂ : B × E → E`** (support; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): `pair(δ, e) ↦ e`. No choice. -/
def decoderId (hπ : ProjectionsAt S) :
    ArrowQuotientHom (.prod (twoSort S) (totalSort S)) (totalSort S) :=
  ArrowQuotientUniversal.snd hπ (twoSort S) (totalSort S)

/-- **A retraction of `ι₁ : 1 + 1 → E`, `[1, const_a]`** (support; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): `inl u ↦ u`, and `inr ⋆ ↦ inl ⋆`, a closed value of `1 + 1` off the image of
`ι₁`. #555's copairing of the identity class and the constant class at `inl ⋆`. No choice. -/
def retract (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hι : arrowQuotientIdentityAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm)) :
    ArrowQuotientHom (totalSort S) (twoSort S) :=
  ArrowQuotientUniversal.copair hk hkc (ArrowQuotientHom.id hι (twoSort S)) (const ha)

/-- **The decoder along the point `a`, `retract ∘ π₂ : 1 × E → 1 + 1`** (support; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): `pair(⋆, inl u) ↦ u`, total, `pair(⋆, inr ⋆) ↦ inl ⋆`
off the pullback set. -/
noncomputable def decoderA (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hι : arrowQuotientIdentityAt S) (hπ : ProjectionsAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm)) :
    ArrowQuotientHom (.prod .one (totalSort S)) (twoSort S) :=
  ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ .one (totalSort S))
    (retract hk hkc hι ha)

/-- **The decoder along the point `b`, the arrow `1 × E → 1`** (support; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): #555's `toUnit`. No choice. -/
def decoderB (hT : ToUnitAt S) : ArrowQuotientHom (.prod .one (totalSort S)) .one :=
  ArrowQuotientUniversal.toUnit hT (.prod .one (totalSort S))

/-- **The kernel pair's leg into `σ`'s domain, `[ι₁ ∘ π₁, ι₂ ∘ π₁]`** (support; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, "The legs are read off the pieces"):
`inl(pair(y, y')) ↦ inl y` and `inr(pair(w, w')) ↦ inr w`, the first component of each piece. -/
noncomputable def kernelLeft (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hπ : ProjectionsAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) : ArrowQuotientHom (kernelSort S) (totalSort S) :=
  ArrowQuotientUniversal.copair hk hkc
    (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.fst hπ (twoSort S) (twoSort S))
      (ArrowQuotientUniversal.inl hj (twoSort S) .one))
    (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.fst hπ .one .one)
      (ArrowQuotientUniversal.inr hj (twoSort S) .one))

/-- **The kernel pair's leg into `p`'s domain, `[ι₁ ∘ π₂, ι₂ ∘ π₂]`** (support; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, "The legs are read off the pieces"):
`inl(pair(y, y')) ↦ inl y'` and `inr(pair(w, w')) ↦ inr w'`, the second component of each piece. -/
noncomputable def kernelRight (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hπ : ProjectionsAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) : ArrowQuotientHom (kernelSort S) (totalSort S) :=
  ArrowQuotientUniversal.copair hk hkc
    (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ (twoSort S) (twoSort S))
      (ArrowQuotientUniversal.inl hj (twoSort S) .one))
    (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ .one .one)
      (ArrowQuotientUniversal.inr hj (twoSort S) .one))

/-- **The kernel pair's decoder `E × E → (1 + 1) × (1 + 1) + 1 × 1`** (support; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; TS record 7229504670, §1, "The mediator is the executed
r°∘⟨τ, u⟩"): #559's `undist : E × ((1 + 1) + 1) → (E × (1 + 1)) + (E × 1)`, then the copairing of
`ι₁ ∘ ⟨retract ∘ π₁, π₂⟩` and the constant at `inr(pair(⋆, ⋆))`. So `pair(inl y, inl y') ↦
inl(pair(y, y'))` and `pair(inr ⋆, inr ⋆) ↦ inr(pair(⋆, ⋆))`, on the pullback set; total, with a
closed value of the apex off it. -/
noncomputable def decoderKernel (hj : InjectionsAt S) (hk : CopairingsAt S)
    (hkc : CopairCongrAt S) (hι : arrowQuotientIdentityAt S) (hπ : ProjectionsAt S)
    (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hu : UndistAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
    (hw : ConstAt S (.prod (totalSort S) .one) (kernelSort S)
      (inrTerm (pairTerm unitTerm unitTerm))) :
    ArrowQuotientHom (.prod (totalSort S) (totalSort S)) (kernelSort S) :=
  ArrowQuotientHom.comp hex hA hc
    (ArrowQuotientDistributive.undist hu (totalSort S) (twoSort S) .one)
    (ArrowQuotientUniversal.copair hk hkc
      (ArrowQuotientHom.comp hex hA hc
        (ArrowQuotientUniversal.pair hpc hpk
          (ArrowQuotientHom.comp hex hA hc
            (ArrowQuotientUniversal.fst hπ (totalSort S) (twoSort S)) (retract hk hkc hι ha))
          (ArrowQuotientUniversal.snd hπ (totalSort S) (twoSort S)))
        (ArrowQuotientUniversal.inl hj (.prod (twoSort S) (twoSort S)) (.prod .one .one)))
      (const hw))

end Decoders

/-! ## TS's recogniser, supplied, and the joint relation -/

/-- **TS's recogniser `D = [pair(z, z) ↦ ⋆]`** (supplied; ledger S1.syntax; TS record 7229504670,
§1, "D = [pair(z, z) ↦ ⋆] recognises the diagonal by variable sharing"; VTs record 7230621504, §2,
item 9, "Supplied but not listed by TS: D = [pair(z, z) ↦ ⋆], the joint split σ×q, the wiring K,
and determinacy"): one star, its guard the non-linear `pair(z, z)` at `(0, [])` and its output `⋆`
at `(1, [])`. Defined on the diagonal only, so no case-defined arrow at a sort with two values
(`recogniserSupplied`): a supplied recogniser. No choice. -/
def recogniser : RawConstellation signature :=
  twoRayStar (rootSite 0) (pairTerm X X) (rootSite 1) unitTerm

/-- **The relation of the joint split `σ × q`** (support; ledger G1.comp): `pair(δ, x) ↦ pair(w,
w')` for `σ δ = w` and `q x = w'`, and nothing else. Where Result S holds. No choice. -/
def JointRel {S : SortSignature} (hs : arrowQuotientSeparationAt S) {Δ X B : CaseSort S.Base}
    (σ : ArrowQuotientHom Δ B) (q : ArrowQuotientHom X B) (y z : Term signature) : Prop :=
  ∃ δ x w w', y = pairTerm δ x ∧ z = pairTerm w w' ∧ ArrowQuotientHom.rel hs σ δ w ∧
    ArrowQuotientHom.rel hs q x w'

/-! ## The targets: the empty-fibre obstruction -/

/-- **The statement: classes with disjoint images have no cone, so no pullback** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `noConeDisjoint_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the review of #559, 6178183346, item 4: "the pullback
claim quantifies over every object"), over every sort signature with a closed value of each sort
where Result S holds, in the owner's category at every proof of its hypotheses: for classes
`σ : B → A` and `q : E → A` whose relations meet at no closed value of `A`,
1. no object has a cone over `E →q A ←σ B` (`NoCone`): a cone from `D` relates the closed value
   `d D` through both legs to one value of `A`, which both relations would reach;
2. so `q` has no pullback along `σ` (`HasPullback`), relative to every object.
#559's `noCone_injections` is the instance `σ = ι₂`, `q = ι₁`. An obstruction in this inhabited
owner: every object has a closed value, so an empty fibre has no apex. It obstructs full
extensional comprehension and equality predicates that must include the empty fibre, not
categories with families in general: constant families already give a possible restricted
regime. No `HMGU`: the composites are the hypotheses' own. -/
def noConeDisjoint : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
      (A B E : CaseSort S.Base) (σ : ArrowQuotientHom B A) (q : ArrowQuotientHom E A),
      (∀ x y z, ArrowQuotientHom.rel hs σ x z → ArrowQuotientHom.rel hs q y z → False) →
        (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True) q σ ∧
          ¬ (arrowQuotientCategoryOf hι hex hA hc hl).HasPullback (fun _ => True) q σ

/-- **The statement: admitted families have inhabited fibres** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `admittedFibres_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the brief's item 1, "reindex along the point of that value, the constant
arrow 1 → A"):
1. *in any category given as data*, an admitted family is carrable relative to every object: its
   chosen cones are pullbacks;
2. *at the owner*, over every sort signature with a closed value of each sort where Result S holds,
   in the owner's category at every proof of its hypotheses: every fibre of a carrable class
   `p : E → Γ` over a closed value `c` of `Γ` is inhabited, `p` relating some closed value of `E` to
   `c`. The pullback along the point `1 → Γ` of `c` has a cone, which `noConeDisjoint` forbids
   when the fibre is empty.
So no admitted family of this owner has an empty fibre over a closed value. It obstructs full
extensional comprehension with the empty fibre, not categories with families in general. -/
def admittedFibres : Prop :=
  (∀ (𝒞 : LocalisedStellar.CategoryData) {E Γ : 𝒞.Obj} (p : 𝒞.Hom E Γ),
      Admitted 𝒞 p → 𝒞.Carrable (fun _ => True) p) ∧
    ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
      ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
        (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
        (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
        (E Γ : CaseSort S.Base) (p : ArrowQuotientHom E Γ),
        (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) p →
          ∀ c, IsValue S Γ c → ∃ e, ArrowQuotientHom.rel hs p e c

/-- **The statement: the D1 test, `ι₁ : 1 → 2` reindexed along `ι₂`** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `d1Test_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the review of #559, 6178183346, item 4: "A precise next D1 test is
whether the fibre of inl:1→2 reindexed along inr:1→2 is admitted and representable: it would force
this missing pullback"), over every sort signature with a closed value of each sort where Result S
holds, in the owner's category at every proof of its hypotheses, `2` being `1 + 1`:
1. *the family*: `ι₁ : 1 → 2`, read as a family over `2`, has the fibre `{⋆}` over `inl ⋆` and the
   empty fibre over `inr ⋆`;
2. *it is not admitted*: no admitted family structure on `ι₁`, and `ι₁` is not even carrable;
3. *its reindexing along `ι₂` is not representable*: no cone over `1 →ι₁ 2 ←ι₂ 1` from any object
   (#559's `noCone_injections`), so no pullback, and no object `P` whose arrows `D → P` map into the
   cones from `D`, at every `D`: the presheaf of the reindexed family's sections is empty at every
   stage, a representable one is not at its own object.
The obstruction is to full extensional comprehension and equality predicates that must include the
empty fibre, not to categories with families in general: constant families already give a possible
restricted regime, and Dybjer's §2.1 asks chosen families, substitution and context comprehension,
not all pullbacks. No `HMGU`. -/
def d1Test : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hj : InjectionsAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc),
      (∀ e, ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inl hj .one .one) e
          (inlTerm unitTerm) ↔ e = unitTerm) ∧
        (∀ e, ¬ ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inl hj .one .one) e
          (inrTerm unitTerm)) ∧
        (Admitted (arrowQuotientCategoryOf hι hex hA hc hl)
          (ArrowQuotientUniversal.inl hj .one .one) → False) ∧
        ¬ (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True)
          (ArrowQuotientUniversal.inl hj .one .one) ∧
        (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True)
          (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one) ∧
        ¬ (arrowQuotientCategoryOf hι hex hA hc hl).HasPullback (fun _ => True)
          (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one) ∧
        ∀ P : CaseSort S.Base, (∀ D : CaseSort S.Base,
          (arrowQuotientCategoryOf hι hex hA hc hl).Hom D P →
            (arrowQuotientCategoryOf hι hex hA hc hl).Cone
              (ArrowQuotientUniversal.inl hj .one .one)
              (ArrowQuotientUniversal.inr hj .one .one) D) →
          False

/-! ## The targets: TS's family -/

/-- **The statement: TS's display map, its parts apart** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `displayMap_holds`; ledger G1.comp, given S0.* and
S1.syntax; TS record 7229504670, §1, "p = [const_a, const_b] is the copairing. It is admissible,
determinate and exhaustive"), over every sort signature with a closed value of each sort:
1. *typing and membership*: `displayArrow` is R_c-shaped at `⊢ ((1 + 1) + 1)^⊥, 1 + 1` and a member
   of it, determinacy neither asked nor given;
2. *determinacy*, apart: it is determinate;
3. *so it is a representative* (`DisplayAt S`);
4. *its relation* is `displayRel`: `inl u ↦ a` and `inr ⋆ ↦ b`, an equality of relations;
5. *its class* is #555's copairing of the constant classes at `a` and at `b`, at every proof of the
   statements that they read: an equality of classes.
No sort oracle, no composite and no `HMGU`. -/
def displayMap : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (RcShaped (arrowQuotientTyping (totalSort S) (twoSort S)) (arrowPlacement 0 1) displayArrow ∧
      arrowSequent (arrowQuotientTyping (totalSort S) (twoSort S)) 0 1 displayArrow) ∧
    Determinate (arrowLocation (arrowQuotientTyping (totalSort S) (twoSort S)) 0 1)
      (arrowPlacement 0 1) displayArrow ∧
    DisplayAt S ∧
    (∀ x y, arrowQuotientRel (totalSort S) (twoSort S) displayArrow x y ↔ displayRel S x y) ∧
    ∀ (hk : CopairingsAt S) (hkc : CopairCongrAt S)
      (ha : ConstAt S (twoSort S) (twoSort S) (inlTerm unitTerm))
      (hb : ConstAt S .one (twoSort S) (inrTerm unitTerm)) (hp : DisplayAt S),
      display hp = ArrowQuotientUniversal.copair hk hkc (const ha) (const hb)

/-- **The statement: the fibres of TS's family, inhabited and not isomorphic** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `displayFibres_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, "A(a) = 1+1 and A(b) = 1";
"The invariant is the fibre sizes, (2, 1)"), over every sort signature with a sort oracle and a
closed value of each sort, where Result S holds:
1. *the fibre over `a`* is `inl(V_{1+1})`, two values; *the fibre over `b`* is `{inr ⋆}`;
2. *every fibre over a closed value of `1 + 1` is inhabited*, consistently with `admittedFibres`;
3. *the fibres' objects are not isomorphic*: in the owner's category at every proof of its
   hypotheses, no class `1 + 1 → 1` is an isomorphism, the two injections `1 → 1 + 1` being
   distinct while `1` is terminal. The pullbacks along the two points have the apexes `1 + 1` and
   `1` (`pullbackAlongPoints`), so the family is not constant.
Equalities of relations; the last clause an inequality of classes. No `HMGU`. -/
def displayFibres : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) → ∀ (hs : arrowQuotientSeparationAt S) (hp : DisplayAt S),
    (∀ e, ArrowQuotientHom.rel hs (display hp) e (inlTerm unitTerm) ↔
        ∃ u, IsValue S (twoSort S) u ∧ e = inlTerm u) ∧
      (∀ e, ArrowQuotientHom.rel hs (display hp) e (inrTerm unitTerm) ↔
        e = inrTerm unitTerm) ∧
      (∀ c, IsValue S (twoSort S) c → ∃ e, ArrowQuotientHom.rel hs (display hp) e c) ∧
      ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
        (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
        (hl : arrowQuotientClassLawsAt hι hex hA hc),
        ¬ ∃ f : ArrowQuotientHom (twoSort S) .one, (arrowQuotientCategoryOf hι hex hA hc hl).IsIso f

/-- **The statement: the pullback along the identity of `B`** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `pullbackAlongIdentity_holds`; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; TS record 7229504670, §1, "Along id_B, P is E itself, with legs p and
η_E"), over every sort signature with a sort oracle, a code of its sorts and a closed value of each
sort, where Result S holds, at every proof of the statements that the operations read: the apex
`E`, the legs `1_E` into `p`'s domain and `p` into `B`, and the decoder `π₂ : B × E → E`
(`decoderId`),
1. satisfy TS's key lemma on values (`ApexValues`);
2. are a pullback by the decoder (`PullbackByDecoder`);
3. are a pullback cone in the owner's category, relative to every object.
No `HMGU`: the existence of composites and of pairings on the classes are hypotheses. -/
def pullbackAlongIdentity : Prop :=
  ∀ (S : SortSignature) (_ : SortOracle S) (_ : SortCode S) (d : CaseSort S.Base → Term signature),
    (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
      (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
      (hp : DisplayAt S),
      ApexValues hs (display hp) (ArrowQuotientHom.id hι (twoSort S))
          (ArrowQuotientHom.id hι (totalSort S)) (display hp) ∧
        PullbackByDecoder hex hA hc hpc hpk (display hp) (ArrowQuotientHom.id hι (twoSort S))
          (ArrowQuotientHom.id hι (totalSort S)) (display hp) (decoderId hπ) ∧
        ∃ c : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp)
            (ArrowQuotientHom.id hι (twoSort S)) (totalSort S),
          c.fst = ArrowQuotientHom.id hι (totalSort S) ∧ c.snd = display hp ∧
            (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c

/-- **The statement: the pullbacks along the two points, the fibres `1 + 1` and `1`** (target,
proved in `CaseTyped.FibreComprehensionProofs`: `pullbackAlongPoints_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; TS record 7229504670, §1, "A(a) = 1+1 and A(b) = 1"; TS's Theorem 4,
"1.A[a] = 1+1 and 1.A[b] = 1"), over every sort signature with a sort oracle, a code of its sorts
and a closed value of each sort, where Result S holds, at every proof of the statements that the
operations read:
1. *along `a : 1 → B`*: the apex `1 + 1`, the legs `ι₁ : 1 + 1 → E` and `1 + 1 → 1`, and the
   decoder `retract ∘ π₂` (`decoderA`);
2. *along `b : 1 → B`*: the apex `1`, the legs `ι₂ : 1 → E` and `1 → 1`, and the decoder
   `1 × E → 1` (`decoderB`);
each satisfying TS's key lemma on values, a pullback by its decoder, and a pullback cone in the
owner's category, relative to every object. The points are the constant classes. No `HMGU`. -/
def pullbackAlongPoints : Prop :=
  ∀ (S : SortSignature) (_ : SortOracle S) (_ : SortCode S) (d : CaseSort S.Base → Term signature),
    (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
      (hT : ToUnitAt S) (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
      (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
      (hp : DisplayAt S) (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
      (hb : ConstAt S .one (twoSort S) (inrTerm unitTerm)),
      (ApexValues hs (display hp) (const ha) (ArrowQuotientUniversal.inl hj (twoSort S) .one)
          (ArrowQuotientUniversal.toUnit hT (twoSort S)) ∧
        PullbackByDecoder hex hA hc hpc hpk (display hp) (const ha)
          (ArrowQuotientUniversal.inl hj (twoSort S) .one)
          (ArrowQuotientUniversal.toUnit hT (twoSort S)) (decoderA hk hkc hι hπ hex hA hc ha) ∧
        ∃ c : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) (const ha) (twoSort S),
          c.fst = ArrowQuotientUniversal.inl hj (twoSort S) .one ∧
            c.snd = ArrowQuotientUniversal.toUnit hT (twoSort S) ∧
            (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c) ∧
      ApexValues hs (display hp) (const hb) (ArrowQuotientUniversal.inr hj (twoSort S) .one)
          (ArrowQuotientUniversal.toUnit hT .one) ∧
        PullbackByDecoder hex hA hc hpc hpk (display hp) (const hb)
          (ArrowQuotientUniversal.inr hj (twoSort S) .one)
          (ArrowQuotientUniversal.toUnit hT .one) (decoderB hT) ∧
        ∃ c : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) (const hb) .one,
          c.fst = ArrowQuotientUniversal.inr hj (twoSort S) .one ∧
            c.snd = ArrowQuotientUniversal.toUnit hT .one ∧
            (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c

/-- **The statement: the kernel pair of `p`** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `kernelPair_holds`; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; TS record 7229504670, §1, "TS covers all the listed cases, the kernel pair of p"), over
every sort signature with a sort oracle, a code of its sorts and a closed value of each sort, where
Result S holds, at every proof of the statements that the operations read: the apex
`(1 + 1) × (1 + 1) + 1 × 1` (`kernelSort`), the sum over the pieces `pair(inl y, inl y')` and
`pair(inr w, inr w')` of the products of their variable sorts; the legs `kernelRight` into `p`'s
domain and `kernelLeft` into `σ = p`'s; and the decoder `decoderKernel`,
1. satisfy TS's key lemma on values;
2. are a pullback by the decoder;
3. are a pullback cone in the owner's category, relative to every object.
No `HMGU`. -/
def kernelPair : Prop :=
  ∀ (S : SortSignature) (_ : SortOracle S) (_ : SortCode S) (d : CaseSort S.Base → Term signature),
    (∀ s, IsValue S s (d s)) →
    ∀ (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
      (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
      (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hu : UndistAt S) (hp : DisplayAt S)
      (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
      (hw : ConstAt S (.prod (totalSort S) .one) (kernelSort S)
        (inrTerm (pairTerm unitTerm unitTerm))),
      ApexValues hs (display hp) (display hp) (kernelRight hj hk hkc hπ hex hA hc)
          (kernelLeft hj hk hkc hπ hex hA hc) ∧
        PullbackByDecoder hex hA hc hpc hpk (display hp) (display hp)
          (kernelRight hj hk hkc hπ hex hA hc) (kernelLeft hj hk hkc hπ hex hA hc)
          (decoderKernel hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw) ∧
        ∃ c : (arrowQuotientCategoryOf hι hex hA hc hl).Cone (display hp) (display hp)
            (kernelSort S),
          c.fst = kernelRight hj hk hkc hπ hex hA hc ∧ c.snd = kernelLeft hj hk hkc hπ hex hA hc ∧
            (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c

/-- **The statement: with principal unifiers, the four pullbacks in the owner's category** (target,
proved in `CaseTyped.FibreComprehensionProofs`: `pullbacksHMGU_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU), over every sort signature with a sort oracle, a code of its sorts
and a closed value of each sort: in
`arrowQuotientCategory O K hd hMGU`, `p` has a pullback cone along the identity of `B` from `E`,
along the point `a` from `1 + 1`, along the point `b` from `1` and along itself from
`(1 + 1) × (1 + 1) + 1 × 1`, relative to every object, at every proof of the statements that `p`
and the points read. `HMGU` gives the existence of composites and of pairings, and nothing else.
Four arrows, not every arrow: no uniformity in `σ` is claimed. -/
def pullbacksHMGU : Prop :=
  ∀ (S : SortSignature) (O : SortOracle S) (K : SortCode S) (d : CaseSort S.Base → Term signature)
    (hd : ∀ s, IsValue S s (d s)) (hMGU : HMGU) (hp : DisplayAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
    (hb : ConstAt S .one (twoSort S) (inrTerm unitTerm)),
    (∃ c : (arrowQuotientCategory O K hd hMGU).Cone (display hp)
        ((arrowQuotientCategory O K hd hMGU).id (twoSort S)) (totalSort S),
      (arrowQuotientCategory O K hd hMGU).IsPullback (fun _ => True) c) ∧
    (∃ c : (arrowQuotientCategory O K hd hMGU).Cone (display hp) (const ha) (twoSort S),
      (arrowQuotientCategory O K hd hMGU).IsPullback (fun _ => True) c) ∧
    (∃ c : (arrowQuotientCategory O K hd hMGU).Cone (display hp) (const hb) .one,
      (arrowQuotientCategory O K hd hMGU).IsPullback (fun _ => True) c) ∧
    ∃ c : (arrowQuotientCategory O K hd hMGU).Cone (display hp) (display hp) (kernelSort S),
      (arrowQuotientCategory O K hd hMGU).IsPullback (fun _ => True) c

/-! ## The targets: the pieces, from the executed cut `D ∘ (σ × q)` -/

/-- **The statement: TS's recogniser is supplied, not a case-defined arrow** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `recogniserSupplied_holds`; ledger G1.comp,
given S0.* and S1.syntax; VTs record 7230621504, §2, item 9; TS record 7229504670, §1), over every
sort signature with a closed value of each sort, at every sort `B`:
1. `D = [pair(z, z) ↦ ⋆]` is a per-star arrow `B × B → 1`, R_c-shaped and determinate;
2. its relation is `pair(w, w) ↦ ⋆` for the closed values `w` of `B`, and nothing else: the
   diagonal;
3. if `B` has two distinct closed values, `D` is no member of `⊢ (B × B)^⊥, 1`, not being
   exhaustive, so no case-defined arrow.
No `HMGU`. -/
def recogniserSupplied : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    ∀ B : CaseSort S.Base,
      PerStarArrow (arrowQuotientTyping (.prod B B) .one) 0 1 recogniser ∧
      RcAdmissible (arrowQuotientTyping (.prod B B) .one) (arrowPlacement 0 1) recogniser ∧
      (∀ x z, arrowQuotientRel (.prod B B) .one recogniser x z ↔
        ∃ w, IsValue S B w ∧ x = pairTerm w w ∧ z = unitTerm) ∧
      ∀ w w', IsValue S B w → IsValue S B w' → w ≠ w' →
        ¬ arrowSequent (arrowQuotientTyping (.prod B B) .one) 0 1 recogniser ∧
          ¬ CaseArrow (arrowQuotientTyping (.prod B B) .one) 0 1 recogniser

/-- **The statement: the pieces of `D ∘ (σ × q)`** (target, proved in
`CaseTyped.FibreComprehensionProofs`: `pieces_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; TS record 7229504670, §1, "For exhaustive σ and q, the pieces are the guards of
the executed cut D∘(σ×q) … Each piece J_kl = pair(π_k, χ_l)θ_kl comes from a unifiable pair of
outputs"; VTs record 7230621504, §2, item 7, "Only the pieces come from execution"), over every
sort signature with a sort oracle, a code of its sorts and a closed value of each sort, where
Result S holds, for classes `σ : Δ → B` and `q : X → B`:
1. *a joint split exists on the classes*: at every proof of the statements that they read, the
   class `⟨σ ∘ π₁, q ∘ π₂⟩ : Δ × X → B × B` has the joint relation `JointRel`, so each of its
   representatives is a joint split;
2. for every representative `J` with the joint relation,
   - *existence*, with principal unifiers: the wired cut of `J` against `D` has an execution;
   - *every execution* `E` is a per-star arrow `Δ × X → 1` relating `pair(δ, x)` to `⋆` exactly
     when `σ` and `q` take `δ` and `x` to one closed value: the instances of the pieces, the guards
     of `E`, are the cones' points, uniformly in `σ`;
   - *its occurrences*, the pieces, are one to one the solvable pairs of a star of `J` and the star
     of `D`: a piece comes from a pair of outputs that unify.
`HMGU` is a hypothesis of existence only. The apex built from the pieces, its legs and its decoder
are TS's written-down rule (VTs §2, item 7), stated for the four arrows of `pullbackAlongIdentity`,
`pullbackAlongPoints` and `kernelPair`, not for every `σ`. -/
def pieces : Prop :=
  ∀ (S : SortSignature) (_ : SortOracle S) (_ : SortCode S) (d : CaseSort S.Base → Term signature),
    (∀ s, IsValue S s (d s)) → ∀ (hs : arrowQuotientSeparationAt S) (Δ X B : CaseSort S.Base)
      (σ : ArrowQuotientHom Δ B) (q : ArrowQuotientHom X B),
      (∀ (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
          (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
          (hc : arrowQuotientCongrAt S) (y z : Term signature),
        ArrowQuotientHom.rel hs (ArrowQuotientUniversal.pair hpc hpk
            (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.fst hπ Δ X) σ)
            (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ Δ X) q)) y z ↔
          JointRel hs σ q y z) ∧
      ∀ J : ArrowQuotientRep (.prod Δ X) (.prod B B),
        (∀ y z, arrowQuotientRel (.prod Δ X) (.prod B B) J.1 y z ↔ JointRel hs σ q y z) →
        (HMGU → ∃ E, CompositeExecution 1 J.1 recogniser E) ∧
        ∀ E, CompositeExecution 1 J.1 recogniser E →
          PerStarArrow (arrowQuotientTyping (.prod Δ X) .one) 0 1 E ∧
          (∀ y z, arrowQuotientRel (.prod Δ X) .one E y z ↔
            ∃ δ x w, y = pairTerm δ x ∧ ArrowQuotientHom.rel hs σ δ w ∧
              ArrowQuotientHom.rel hs q x w ∧ z = unitTerm) ∧
          ∃ pairOf : E.Occurrence → Nat × Nat, (∀ o o', pairOf o = pairOf o' → o = o') ∧
            ∀ k j, SolvablePair J.1 recogniser k j ↔ ∃ o, pairOf o = (k, j)

end FibreComprehension

end TranscendentalSyntax.MLL.CaseTyped
