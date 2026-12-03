import Experiments.CaseTyped.ArrowQuotientUniversal

/-!
# R_c⁺: distributivity at the quotient owner, and no equaliser of the injections `1 → 2`, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, what the
review of #555 sets next (6176968952, item 6: "(a) Prove existing distributiveNat at the generic
owner first: the canonical distribution arrow built from injections/pairings has an explicit
inverse, with actual-cut inverse laws, not inferred merely from products/coproducts; instantiate
at N"; "(c) Record a small native dependent-comprehension obstruction: the two injections
i0,i1:1→2 are distinct; any e:E→1 equals the terminal arrow, hence i0∘e≠i1∘e since a closed value
supplies a point 1→E. There is no equalizer (nor pullback of the two injections) in this inhabited
owner"). The owner is `CaseTyped.ArrowQuotient`'s, with #555's terminal object, binary coproducts
and binary products (`CaseTyped.ArrowQuotientUniversal`): the `≃_c`-classes of the case-defined
arrows at the fixed typing over a sort signature `S`, composition by execution. It is one typed
category built from interaction, not the unique or a logically prior calculus. Statement first:
this module holds the definitions and every target as a `def … : Prop`, **with no proof but those
a definition needs**. The statements were committed before any proof; the five targets are now
proved, each in full, in `CaseTyped.ArrowQuotientDistributiveProofs`, and P3's
`Naturals.distributiveNat` from them, as stated, in
`CaseTyped.Naturals.ArrowQuotientDistributiveInstances`.

**What it defines**, over a sort signature `S`.
- *The distribution's relation* (`distRel`): `inl(pair(u, v)) ↦ pair(u, inl v)` and
  `inr(pair(u, w)) ↦ pair(u, inr w)`, for closed values `u`, `v`, `w`; `Naturals.distributiveNat`'s
  relation, over `S`.
- *The canonical arrow `(A × B) + (A × C) → A × (B + C)`, by actual constructions*
  (`BranchExecution`, `DistributionExecution`): a copairing (`CopairOf`) of two pairing executions
  (`PairingExecution`) of `π₁` with an execution of the cut of `π₂` against `ι₁`, or `ι₂`
  (`CompositeExecution`): `[⟨π₁, ι₁ ∘ π₂⟩, ⟨π₁, ι₂ ∘ π₂⟩]`, each step an actual cut or the
  written-out copairing. On the classes (`dist`): #555's copairing of #555's pairings of the
  projections' classes with the composites of the second projection's class and the injections'.
- *The explicit inverse, written out* (`undistStar`, `undistArrow`): two stars,
  `[+(0)(pair(x, inl y)), −(1)(inl(pair(x, y)))]` and
  `[+(0)(pair(x, inr y)), −(1)(inr(pair(x, y)))]`, `(a, inl b) ↦ inl (a, b)` and
  `(a, inr c) ↦ inr (a, c)`; that it is a representative at every three sorts (`UndistAt`), and its
  class (`undist`).

**What it states.** Each is a target, proved as `X_holds`.
- *The canonical arrow* (`canonicalArrow`): an actual construction exists with `HMGU`; every one
  is R_c-shaped, a member of `⊢ ((A × B) + (A × C))^⊥, A × (B + C)` and has the relation `distRel`,
  at every three sorts, its determinacy apart; its class is `dist`, at every proof of the statements
  that `dist` reads; and the relation of `dist` is `distRel`.
- *The inverse* (`inverseArrow`): typing and membership, determinacy apart, so a representative,
  with the converse relation of `distRel`.
- *The inverse laws* (`inverseLaws`): through actual cuts, every execution of the cut of an actual
  construction against the inverse, and of the inverse against it, is `≃_c` to the identity star;
  on the classes, through the owner's composition, both composites are the identity classes; so
  `dist` is an isomorphism (`IsIso`) in the owner's category, at every proof of its hypotheses.
- *With principal unifiers* (`distributive`): in `arrowQuotientCategory O K hd hMGU`, `dist` is an
  isomorphism at every three sorts.
- *No equaliser of the injections* (`noEqualiser`): over a signature with a sort oracle and a closed
  value of each sort, `ι₁, ι₂ : 1 → 2` are distinct classes; for every `E` and every class
  `e : E → 1`, `ι₁ ∘ e ≠ ι₂ ∘ e`; so they have no equaliser, no cone and no pullback in the owner's
  category, relative to every object.

**Which hypothesis each statement takes.** A closed value of each sort (`d`), for typing and
membership, as IC6 asks inhabited sorts; a sort oracle, for D1-b (`≃_c` is equality of the
relations); a code of the sorts, for the pairing's closure, as #555's pairing lemmas take one.
`HMGU` is a hypothesis of existence only: of an actual construction (its composites and pairing
executions), in `canonicalArrow`'s first clause, and of composites and pairings in `distributive`
(the category `arrowQuotientCategory`). No law about supplied executions takes it; the statements
on classes take the owner's `arrowQuotientExecutionsAt` and #555's `PairingClassesAt`, as #555's
do. Without `HMGU` the laws are no unconditional total category: composition still reads the
owner's all-representative `arrowQuotientExecutionsAt`, and pairing `PairingClassesAt`.

**Which category and which equality.** The category is the owner's at `S`
(`arrowQuotientCategoryOf`, at every proof of its hypotheses, or `arrowQuotientCategory` with
`HMGU`), with #555's operations; `≃_c` of representatives at the location of `⊢ A^⊥, B` (`EquivC`);
equalities of classes (`ArrowQuotientHom`); equalities of relations between closed terms
(`arrowQuotientRel`, `ArrowQuotientHom.rel`); and `LocalisedStellar.CategoryData`'s `IsIso`,
`NoCone` and `HasPullback`, whose equations are of classes. The equaliser is written out on the
hom-types: `CategoryData` has none, and none is added.

**Source contract.** The review of #555 (6176968952), item 6 (a) and (c), quoted above, and its
item 5 for the fixture at N (in `CaseTyped.Naturals.ArrowQuotientDistributiveCalibration`); its
wording: "This is finite products and binary coproducts, not bicartesian or cartesian closed";
"Do not describe the laws without HMGU as an unconditional total category"; "do not claim all CwFs
require all pullbacks"; "not an indiscriminate proliferation of categorical wrappers". IK's report,
l. 88 ("1 is terminal, and the category is distributive") and l. 333 ("the category is
distributive"); VIK's report, l. 184 ("Distributivity: the inverse map is PM") and l. 191
("N×(2+N) ≅ N×2+N×N: both composites equal the identity exactly"), as `Naturals.distributiveNat`
cites them. Read-only in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md).
The canonical arrow's constructions are #555's (`CaseTyped.ArrowQuotientUniversal`), with the
signature as a parameter; the inverse is written out here, as IK writes `u` for `[z, s]`.

**What is not claimed.**
- *Exponentials*, cartesian closure, or that the category is bicartesian (it has no initial object,
  `arrowQuotientNoInitial`): finite products and binary coproducts, and distributivity is one more
  law of them.
- *Comprehension, dependent types or a category with families*: `noEqualiser` is an obstruction in
  this inhabited owner, which motivates a separately admitted family or an extension with an empty
  type; it claims nothing about what every category with families must have.
- *That composites or pairings exist with no `HMGU`*, or that the owner is the unique or a
  logically prior calculus.
- *Anything at a signature with an uninhabited sort*, or about identity types, univalence or HoTT.

**Reading choices.**
- *The canonical arrow is the copairing of the two pairings `⟨π₁, ι_c ∘ π₂⟩`*, the arrow
  `[⟨π₁, ι₁ ∘ π₂⟩, ⟨π₁, ι₂ ∘ π₂⟩]`, in each of its two readings: by actual constructions on
  representatives (`DistributionExecution`, a relation, as `CopairOf` and `PairingExecution` are),
  and by #555's operations on the classes (`dist`).
- *The inverse is written out*, a case split on the second factor, not built from the universal
  properties: no exponential is available to build it.
- *Statements, not data*: the operations on classes take the statements that they read, as #555's.
- *Laws on representatives quantify over every actual cut*, so that they hold whichever execution
  the composition chose.
- *`2` is written `1 + 1`*, `.sum .one .one`, a sort of every signature, as the owner's
  `arrowQuotientNoInitial` writes it.

**Choice.** No `Classical.choice`: `distRel`, `undistStar`, `undistArrow`, `UndistAt`, `undist` and
the targets `inverseArrow`. `BranchExecution` and `DistributionExecution` mention
`CompositeExecution` and `PairingExecution`, which use it, as the owner's statements do; so do the
other targets. `dist` reads #555's `pair` and the owner's composition, which choose by
`Classical.choose`.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`distRel`, `UndistAt` and `undist` (G1.comp); `undistStar` and `undistArrow` (G1.comp, given S0.*);
`BranchExecution` and `DistributionExecution` (G1.comp, given S0.*, S1.syntax and S1.wire); `dist`
(G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU, the existence of pairings being its
hypothesis). Targets (generated, lean proved, each by its `X_holds`): `inverseArrow`
(G1.comp, given S0.*); `inverseLaws` (G1.comp, given S0.*, S1.syntax and S1.wire); `canonicalArrow`
and `distributive` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU); `noEqualiser` (G1.comp,
given S0.*, S1.syntax and S1.wire).

**Imports.** `CaseTyped.ArrowQuotientUniversal`, for #555's statements and operations (`inl`,
`inr`, `fst`, `snd`, `copair`, `pair` and what they read), and through it the owner
(`CaseTyped.ArrowQuotientProofs`: `arrowQuotientCategory`), the injections and the copairing
(`CaseTyped.Coproducts`: `injArrow`, `injTerm`, `CopairOf`), the projections
(`CaseTyped.ProductExecutions`: `projArrow`) and the pairing by execution
(`CaseTyped.ProductPairing`: `PairingExecution`). No module of an extension and no calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)

namespace ArrowQuotientDistributive

/-! ## The distribution's relation -/

/-- **The relation of the distribution `(A × B) + (A × C) → A × (B + C)`, over a sort signature**
(support; ledger G1.comp; IK report l. 88): `inl(pair(u, v))` to `pair(u, inl v)` and
`inr(pair(u, w))` to `pair(u, inr w)`, for closed values `u` of `A`, `v` of `B` and `w` of `C`, and
nothing else. `Naturals.distributiveNat` writes it at N, in these words. No choice. -/
def distRel (S : SortSignature) (A B C : CaseSort S.Base) (x y : Term signature) : Prop :=
  (∃ u v, IsValue S A u ∧ IsValue S B v ∧ x = inlTerm (pairTerm u v) ∧
      y = pairTerm u (inlTerm v)) ∨
    ∃ u w, IsValue S A u ∧ IsValue S C w ∧ x = inrTerm (pairTerm u w) ∧
      y = pairTerm u (inrTerm w)

/-! ## The canonical arrow, by actual constructions and on the classes -/

/-- **`P` is the branch `⟨π₁, ι_c ∘ π₂⟩`, by execution** (support; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): for some execution `E` of the wired cut of the second projection against
the injection `ι_c` (`CompositeExecution`, `π₂` first), `P` is a pairing execution of the first
projection and `E` (`PairingExecution`). For `c = false` it is an arrow `A × B → A × (B + C)`, for
`c = true` an arrow `A × C → A × (B + C)`, at every three sorts: the syntax reads no sort. A
relation, as `PairingExecution` is. -/
def BranchExecution (c : Bool) (P : RawConstellation signature) : Prop :=
  ∃ E, CompositeExecution 1 (projArrow true) (injArrow c) E ∧
    PairingExecution 0 (projArrow false) E P

/-- **`F` is the canonical arrow `[⟨π₁, ι₁ ∘ π₂⟩, ⟨π₁, ι₂ ∘ π₂⟩]`, by actual constructions**
(support; ledger G1.comp, given S0.*, S1.syntax and S1.wire): a copairing (`CopairOf`) of the two
branches, each by execution (`BranchExecution`). An arrow `(A × B) + (A × C) → A × (B + C)` at every
three sorts (`canonicalArrow`). A relation: every statement about it holds for every choice of the
executions and of the copairing's indexing. -/
def DistributionExecution (F : RawConstellation signature) : Prop :=
  ∃ P₀ P₁, BranchExecution false P₀ ∧ BranchExecution true P₁ ∧ CopairOf (rootSite 0) P₀ P₁ F

section Classes

variable {S : SortSignature}

/-- **The canonical arrow on the classes** (support; ledger G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU, the existence of pairings being its hypothesis): #555's copairing of #555's pairings
`⟨π₁, ι₁ ∘ π₂⟩ : A × B → A × (B + C)` and `⟨π₁, ι₂ ∘ π₂⟩ : A × C → A × (B + C)`, each of the
first projection's class with the owner's composite of the second projection's class and an
injection's. It reads the statements that its operations read, and no `HMGU`; every actual
construction lies in it (`canonicalArrow`). -/
noncomputable def dist (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientHom (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) :=
  ArrowQuotientUniversal.copair hk hkc
    (ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientUniversal.fst hπ A B)
      (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ A B)
        (ArrowQuotientUniversal.inl hj B C)))
    (ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientUniversal.fst hπ A C)
      (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ A C)
        (ArrowQuotientUniversal.inr hj B C)))

end Classes

/-! ## The explicit inverse, written out -/

/-- **The `c`-th star of the inverse** (support; ledger G1.comp, given S0.*): for `c = false`,
`[+(0)(pair(x, inl y)), −(1)(inl(pair(x, y)))]`, the case `(a, inl b) ↦ inl (a, b)`; for `c = true`,
`[+(0)(pair(x, inr y)), −(1)(inr(pair(x, y)))]`, the case `(a, inr c) ↦ inr (a, c)`. The input at
`(0, [])`, the output at `(1, [])`, at the arrows' placement, with no pad. No choice. -/
def undistStar (c : Bool) : RawStar signature :=
  listStar [LocalisedStellar.siteRay true (rootSite 0) (pairTerm X (injTerm c (.var 1))),
    LocalisedStellar.siteRay false (rootSite 1) (injTerm c (pairTerm X (.var 1)))]

/-- **The inverse `A × (B + C) → (A × B) + (A × C)`, written out** (support; ledger G1.comp, given
S0.*; VIK report l. 184, "Distributivity: the inverse map is PM"): the two stars of `undistStar`,
`[pair(x, inl y) ↦ inl(pair(x, y)) | pair(x, inr y) ↦ inr(pair(x, y))]`, a case split on the second
factor. Its variables take their sorts star by star. Not built from the universal properties. No
choice. -/
def undistArrow : RawConstellation signature :=
  RawConstellation.ofList [undistStar false, undistStar true]

/-- **The inverse is a representative at every three sorts of `S`** (support, a statement's shape;
ledger G1.comp): `undistArrow` is a case-defined arrow `A × (B + C) → (A × B) + (A × C)` at the
fixed typing. It holds over a signature with a closed value of each sort (`inverseArrow`). No
choice. -/
def UndistAt (S : SortSignature) : Prop :=
  ∀ A B C : CaseSort S.Base,
    CaseArrow (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C))) 0 1
      undistArrow

/-- **The inverse's class** (support; ledger G1.comp): that of `undistArrow`, given that it is a
representative. No choice. -/
def undist {S : SortSignature} (hu : UndistAt S) (A B C : CaseSort S.Base) :
    ArrowQuotientHom (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)) :=
  ArrowQuotientHom.ofRep ⟨undistArrow, hu A B C⟩

/-! ## The targets: the canonical arrow and its inverse -/

/-- **The statement: the canonical arrow, by actual constructions, its parts apart** (target,
proved in `CaseTyped.ArrowQuotientDistributiveProofs`: `canonicalArrow_holds`; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #555, 6176968952, item 6 (a), "the
canonical distribution arrow built from injections/pairings"; IK report l. 333), over every sort
signature:
1. *existence*, with principal unifiers (`HMGU`), a sort oracle, a code of the sorts and a closed
   value of each sort: an actual construction exists, its composites and pairing executions by
   `HMGU`, its copairing written out;
2. *typing, membership and relation*, with a sort oracle, a code and values, at every three sorts:
   every actual construction is R_c-shaped and a member of `⊢ ((A × B) + (A × C))^⊥, A × (B + C)`,
   with the relation `distRel`, an equality of relations; determinacy is neither asked nor given;
3. *determinacy*, apart: every actual construction is determinate;
4. *its class*: at every proof of the statements that `dist` reads, every actual construction that
   is a representative lies in the class `dist`: an equality of classes;
5. *the relation of the class*: where Result S holds, the relation of `dist` is `distRel`.

`HMGU` is a hypothesis of clause 1 only; clauses 2 to 5 are about supplied executions and the
statements that the operations read. -/
def canonicalArrow : Prop :=
  ∀ S : SortSignature,
    (HMGU → SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) → ∃ F, DistributionExecution F) ∧
    ∀ (_ : SortOracle S) (_ : SortCode S) (d : CaseSort S.Base → Term signature),
      (∀ s, IsValue S s (d s)) →
      (∀ (A B C : CaseSort S.Base) (F : RawConstellation signature), DistributionExecution F →
        RcShaped (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
            (arrowPlacement 0 1) F ∧
          arrowSequent (arrowQuotientTyping (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)))
            0 1 F ∧
          ∀ x y, arrowQuotientRel (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C)) F x y ↔
            distRel S A B C x y) ∧
      (∀ (A B C : CaseSort S.Base) (F : RawConstellation signature), DistributionExecution F →
        Determinate (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
          (.prod A (.sum B C))) 0 1) (arrowPlacement 0 1) F) ∧
      (∀ (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
          (hπ : ProjectionsAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
          (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
          (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base)
          (F : ArrowQuotientRep (.sum (.prod A B) (.prod A C)) (.prod A (.sum B C))),
        DistributionExecution F.1 →
          dist hj hk hkc hπ hpc hpk hex hA hc A B C = ArrowQuotientHom.ofRep F) ∧
      ∀ (hs : arrowQuotientSeparationAt S) (hj : InjectionsAt S) (hk : CopairingsAt S)
        (hkc : CopairCongrAt S) (hπ : ProjectionsAt S) (hpc : PairingClassesAt S)
        (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S)
        (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base)
        (x y : Term signature),
        ArrowQuotientHom.rel hs (dist hj hk hkc hπ hpc hpk hex hA hc A B C) x y ↔
          distRel S A B C x y

/-- **The statement: the written-out inverse, its parts apart** (target, proved in
`CaseTyped.ArrowQuotientDistributiveProofs`: `inverseArrow_holds`; ledger G1.comp, given S0.*; the
review of #555, 6176968952, item 6 (a), "has an explicit inverse"; VIK report l. 184), over every
sort signature with a closed value of each sort, at every three sorts `A`, `B` and `C`:
1. *typing and membership*: `undistArrow` is R_c-shaped at `⊢ (A × (B + C))^⊥, (A × B) + (A × C)`
   and a member of it;
2. *determinacy*, apart: it is literally determinate;
3. *so it is a representative* (`UndistAt S`): the class `undist` exists;
4. *its relation* is the converse of `distRel`: it relates `pair(u, inl v)` to `inl(pair(u, v))`
   and `pair(u, inr w)` to `inr(pair(u, w))`, and nothing else; an equality of relations.

No sort oracle and no `HMGU`: no composite enters. -/
def inverseArrow : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (∀ A B C : CaseSort S.Base,
      RcShaped (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)))
          (arrowPlacement 0 1) undistArrow ∧
        arrowSequent (arrowQuotientTyping (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C))) 0 1
          undistArrow) ∧
    (∀ A B C : CaseSort S.Base,
      Determinate (arrowLocation (arrowQuotientTyping (.prod A (.sum B C))
        (.sum (.prod A B) (.prod A C))) 0 1) (arrowPlacement 0 1) undistArrow) ∧
    UndistAt S ∧
    ∀ (A B C : CaseSort S.Base) (x y : Term signature),
      arrowQuotientRel (.prod A (.sum B C)) (.sum (.prod A B) (.prod A C)) undistArrow x y ↔
        distRel S A B C y x

/-- **The statement: the inverse laws, through actual cuts and on the classes** (target,
proved in `CaseTyped.ArrowQuotientDistributiveProofs`: `inverseLaws_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; the review of #555, 6176968952, item 6 (a), "with actual-cut inverse
laws, not inferred merely from products/coproducts"; VIK report l. 191, "both composites equal the
identity exactly"), over every sort signature with a sort oracle, a code of its sorts and a closed
value of each sort, given Lemma A at the fixed typing:
1. *through actual cuts*: for every actual construction `F` (`DistributionExecution`), every
   execution `E` of the wired cut of `F` against `undistArrow` is `≃_c` to the identity star at
   `⊢ ((A × B) + (A × C))^⊥, (A × B) + (A × C)`, and every execution of the cut of `undistArrow`
   against `F` is `≃_c` to it at `⊢ (A × (B + C))^⊥, A × (B + C)`; no `HMGU`, the executions being
   supplied;
2. *on the classes*, through the owner's composition, at every proof of the statements that the
   operations read: `undist ∘ dist = 1` and `dist ∘ undist = 1`, equalities of classes;
3. *in the owner's category*, at every proof of its hypotheses: `dist` is an isomorphism
   (`LocalisedStellar.CategoryData.IsIso`), with inverse `undist`.

No `HMGU`: the existence of composites and of pairings on the classes are the hypotheses
`arrowQuotientExecutionsAt S` and `PairingClassesAt S`, which `HMGU` gives. Not inferred from the
universal properties: the composites are executed, and their relations computed by Lemma A. -/
def inverseLaws : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) → ∀ hA : arrowQuotientLemmaAAt S,
    (∀ (A B C : CaseSort S.Base) (F E : RawConstellation signature), DistributionExecution F →
      (CompositeExecution 1 F undistArrow E →
          EquivC (arrowLocation (arrowQuotientTyping (.sum (.prod A B) (.prod A C))
            (.sum (.prod A B) (.prod A C))) 0 1) E Fixtures.idArrow) ∧
        (CompositeExecution 1 undistArrow F E →
          EquivC (arrowLocation (arrowQuotientTyping (.prod A (.sum B C)) (.prod A (.sum B C))) 0 1)
            E Fixtures.idArrow)) ∧
    (∀ (hu : UndistAt S) (hι : arrowQuotientIdentityAt S) (hj : InjectionsAt S)
        (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
        (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S)
        (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base),
      ArrowQuotientHom.comp hex hA hc (dist hj hk hkc hπ hpc hpk hex hA hc A B C)
          (undist hu A B C) = ArrowQuotientHom.id hι (.sum (.prod A B) (.prod A C)) ∧
        ArrowQuotientHom.comp hex hA hc (undist hu A B C)
            (dist hj hk hkc hπ hpc hpk hex hA hc A B C) =
          ArrowQuotientHom.id hι (.prod A (.sum B C))) ∧
    ∀ (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
      (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hι : arrowQuotientIdentityAt S)
      (hex : arrowQuotientExecutionsAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc) (A B C : CaseSort S.Base),
      (arrowQuotientCategoryOf hι hex hA hc hl).IsIso (dist hj hk hkc hπ hpc hpk hex hA hc A B C)

/-- **The statement: with principal unifiers, the canonical arrow is an isomorphism in the owner's
category, at every three sorts** (target, proved in
`CaseTyped.ArrowQuotientDistributiveProofs`: `distributive_holds`; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; IK report l. 88, "the category is distributive"), over every sort
signature with a sort oracle, a code of its sorts and a closed value of each sort:
`arrowQuotientCategory O K hd hMGU` has `dist` an isomorphism, at every proof of the statements
that `dist` reads. One more law of its finite products and binary coproducts: not cartesian
closure, and not a bicartesian category, which would need an initial object. `HMGU` gives the
existence of composites and of pairings, and nothing else. -/
def distributive : Prop :=
  ∀ (S : SortSignature) (O : SortOracle S) (K : SortCode S) (d : CaseSort S.Base → Term signature)
    (hd : ∀ s, IsValue S s (d s)) (hMGU : HMGU) (hj : InjectionsAt S) (hk : CopairingsAt S)
    (hkc : CopairCongrAt S) (hπ : ProjectionsAt S) (hpc : PairingClassesAt S)
    (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (A B C : CaseSort S.Base),
    (arrowQuotientCategory O K hd hMGU).IsIso (dist hj hk hkc hπ hpc hpk hex hA hc A B C)

/-! ## The target: no equaliser of the injections `1 → 2` -/

/-- **The statement: the injections `ι₁, ι₂ : 1 → 2` have no equaliser, no cone and no pullback, in
this inhabited owner** (target, proved in `CaseTyped.ArrowQuotientDistributiveProofs`:
`noEqualiser_holds`; ledger G1.comp, given S0.*, S1.syntax and S1.wire; the review of #555,
6176968952, item 6 (c): "the two injections i0,i1:1→2 are distinct; any e:E→1 equals the terminal
arrow, hence i0∘e≠i1∘e since a closed value supplies a point 1→E. There is no equalizer (nor
pullback of the two injections) in this inhabited owner"), over every sort signature with a sort
oracle and a closed value of each sort, `2` being `1 + 1`:
1. *the injections are distinct classes* `1 → 2`;
2. *no arrow into `1` equalises them*: for every sort `E` and every class `e : E → 1`, at every
   proof of the statements that composition reads, `ι₁ ∘ e ≠ ι₂ ∘ e`;
3. *so no equaliser*, written out on the hom-types: no class `e : E → 1` with `ι₁ ∘ e = ι₂ ∘ e`
   through which every such class factors uniquely;
4. *and, in the owner's category at every proof of its hypotheses*, no cone over the cospan
   `1 →ι₁ 2 ←ι₂ 1` from any object (`NoCone`), so no pullback of the two injections
   (`HasPullback`), relative to every object.

An obstruction in this inhabited owner only: it motivates a separately admitted family or an
extension with an empty type. It claims nothing about every category with families, and nothing
of comprehension or dependent types. No `HMGU`: the hom-types read none, and the composites are
the hypotheses' own. -/
def noEqualiser : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) → ∀ hj : InjectionsAt S,
    ArrowQuotientUniversal.inl hj .one .one ≠ ArrowQuotientUniversal.inr hj .one .one ∧
    (∀ (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
        (hc : arrowQuotientCongrAt S) (E : CaseSort S.Base) (e : ArrowQuotientHom E .one),
      ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inl hj .one .one) ≠
        ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inr hj .one .one)) ∧
    (∀ (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
        (hc : arrowQuotientCongrAt S),
      ¬ ∃ (E : CaseSort S.Base) (e : ArrowQuotientHom E .one),
        ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inl hj .one .one) =
            ArrowQuotientHom.comp hex hA hc e (ArrowQuotientUniversal.inr hj .one .one) ∧
          ∀ (Z : CaseSort S.Base) (z : ArrowQuotientHom Z .one),
            ArrowQuotientHom.comp hex hA hc z (ArrowQuotientUniversal.inl hj .one .one) =
                ArrowQuotientHom.comp hex hA hc z (ArrowQuotientUniversal.inr hj .one .one) →
              ∃ m : ArrowQuotientHom Z E, ArrowQuotientHom.comp hex hA hc m e = z ∧
                ∀ m' : ArrowQuotientHom Z E, ArrowQuotientHom.comp hex hA hc m' e = z → m' = m) ∧
    ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc),
      (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True)
          (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one) ∧
        ¬ (arrowQuotientCategoryOf hι hex hA hc hl).HasPullback (fun _ => True)
          (ArrowQuotientUniversal.inl hj .one .one) (ArrowQuotientUniversal.inr hj .one .one)

end ArrowQuotientDistributive

end TranscendentalSyntax.MLL.CaseTyped
