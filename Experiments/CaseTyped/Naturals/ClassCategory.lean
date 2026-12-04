import Experiments.CaseTyped.Naturals.PMCutsTargets
import Experiments.CaseTyped.Naturals.Conservativity
import Experiments.CaseTyped.ArrowQuotientUniversal

/-!
# R_c⁺ with N: composition and pairing on the classes, with no `HMGU`, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the step that
the review of #555 sets (6176968952, item 6 (b): "Pursue HMGU-free class-level composition and
pairing via a proved suitable representative existence theorem, not a silent weakening of the old
contract"). For composition, #558's representative existence theorem is that suitable theorem: at
N, every class has a representative with linear guards, which every first representative cuts
(`PMCuts.classExecutionsNat`), so the class-level interface `PMCuts.ClassExecutionsAt natSignature`
holds with no `HMGU`; and the relation of its composite `PMCuts.classComp` is the relational
composite (`PMCuts.classCompositionNat`). Statement first: this module holds the definitions and
every target as a `def … : Prop`, **with no proof but those a definition needs**, and nothing here
is a hypothesis of a definition of an existing module. Every name is in the namespace
`Naturals.ClassCategory`. The statements were committed before any proof; item 1's three targets,
`ClassCategory.laws`, `ClassCategory.congruence` and `ClassCategory.comparison`, item 2's five,
`ClassCategory.linearPairings`, `ClassCategory.pairingClasses`, `ClassCategory.pairLaws`,
`ClassCategory.products` and `ClassCategory.productComparison`, and item 3's two,
`ClassCategory.terminalObject` and `ClassCategory.coproducts`, are now proved, each in full, in
`CaseTyped.Naturals.ClassCategoryProofs`, each as `ClassCategory.X_holds`; so are the two added
after the review of #558, `ClassCategory.noRetraction` and `ClassCategory.notRetract`, which were
committed before their proofs too.

**What it defines.**
- `ClassCategory.comp hcl`: #558's class-level composite at N, at a proof `hcl` of the interface
  and at Lemma A at N, which takes no `HMGU`.
- `ClassCategory.ClassLaws hcl`: the unit and associativity equations of that composite, with the
  owner's identity classes (`NatHom.id`).
- `ClassCategory.categoryOf hcl hl`: the classes at N with that composite and the owner's
  identities, as `LocalisedStellar.CategoryData`, given the equations: the sorts of N's signature as
  objects and the owner's hom-types `ArrowQuotientHom` as arrows, as in `arrowQuotientCategoryOf`.
  Its composition is #558's class-level composite, not the owner's `ArrowQuotientHom.comp`, which
  reads `arrowQuotientExecutionsAt`. *An experimental bundle*, the one this module adds: exactly
  the objects, hom-types and identities of `natCaseArrowCategory`, with the class-level composite
  as composition, to be consolidated at the owner once the laws are proved; not a second permanent
  category API (the review of #558, its item 4: "Do not create a second permanent competing
  category API; consolidate at the owner once laws are proved").

**What it states**, each a target, in the brief's order.
1. *Composition on the classes at N, with no `HMGU`.*
   - `ClassCategory.laws`: for every proof of the interface at N, the unit and associativity
     equations hold.
   - `ClassCategory.congruence`: for every proof of the interface at N, every actual cut of any two
     representatives, when one exists, computes the class-level composite.
   - `ClassCategory.comparison`: under `HMGU`, the category on the classes is
     `natCaseArrowCategory hMGU`, as an equality of the bundles.
2. *Pairing on the classes at N, with no `HMGU`.*
   - `ClassCategory.linearPairings`: over every sort signature with a sort oracle, a code of its
     sorts and a closed value of each sort, every two representatives whose guards are linear have
     a pairing execution (#555's `PairingExecution`), with no `HMGU`.
   - `ClassCategory.pairingClasses`: at N, every two classes have representatives with linear
     guards and a pairing execution; so #555's `ArrowQuotientUniversal.PairingClassesAt
     natSignature` holds, with no `HMGU`.
   - `ClassCategory.pairLaws`: every representative into `B × C` cuts each projection, with no
     `HMGU`; every actual pairing execution computes #555's pairing on the classes; and β and η,
     through actual cuts, with the class-level composite.
   - `ClassCategory.products`: with pairings on the classes, `B × C` is a product in the category
     on the classes, relative to every sort.
   - `ClassCategory.productComparison`: under `HMGU`, the product there is the product of
     `natCaseArrowCategory hMGU`; and the class of every joint refinement of two representatives,
     the mediating arrow of `Naturals.productsNat`, is the pairing class.
3. *The terminal object and coproducts.*
   - `ClassCategory.terminalObject`: `1` is terminal in the category on the classes.
   - `ClassCategory.coproducts`: every representative out of `B + C` is cut by each injection, with
     no `HMGU`; and `B + C` is a coproduct in the category on the classes.
- *After items 1 and 2, #558's no-retraction results in the bundle*, added after the review of
  #558 (c7391521504, item 4: "Then lift the embedding/no-retraction and other categorical results
  where their only HMGU dependency is composition"), and committed before their proofs:
  - `ClassCategory.noRetraction`: #558's `PMCuts.generatedEmbeddingNoRetraction`, restated in the
    bundle with no `HMGU`: no arrow from a sort with a base sort into a lifted generated type has
    a retraction;
  - `ClassCategory.notRetract`: #558's `PMCuts.generatedEmbeddingNotRetract`, restated likewise:
    `N` is a retract of no lifted generated type, nor of an object isomorphic to one.
  The original statements are unchanged; the embedding's transfer, whose composition on the
  generated side takes `HMGU` too, is not restated, so the image's objects are named as the lifts.

**The two existences, never mixed.**
- *For every representative*: the owner's `arrowQuotientExecutionsAt`, and #555's `PairingsAt`.
  Neither is stated here with no `HMGU`, and neither is weakened: the owner's
  `arrowQuotientExecutionsAt`, which asks it of every two representatives, is untouched, and the
  owner's composition `ArrowQuotientHom.comp` still reads it.
- *On classes*: #558's `PMCuts.ClassExecutionsAt` and #555's `PairingClassesAt`, each an
  existence of an actual execution of some representatives of every two classes. The category here
  is on classes; its operations are computed by actual executions of chosen representatives, and
  congruence says that every actual execution agrees (`ClassCategory.congruence`, and #555's
  `pair_ofRep` for pairings).
- *For the representatives with linear guards*: `ClassCategory.linearPairings`, for every two such
  representatives. Not for every two representatives.

**Which equality each statement is about.** Equalities of `≃_c`-classes, in the owner's hom-types
(`ArrowQuotientHom`, which `NatHom` is); the universal properties of
`LocalisedStellar.CategoryData` (`IsTerminal`, `IsCoprod`, `IsProd`), whose equations are of
classes; and, in `ClassCategory.comparison`, an equality of two `LocalisedStellar.CategoryData`.
The category is the classes at N with `ClassCategory.comp`, written `categoryOf hcl hl`; the owner's
category at N is `natCaseArrowCategory hMGU`. `≃_c` is not the finer contextual equality of the
contexts with pairing.

**Where `HMGU` is.** Only `ClassCategory.comparison` and the first clause of
`ClassCategory.productComparison` take it, to compare with `natCaseArrowCategory hMGU`, whose
composition takes it. Every other statement takes no `HMGU`: `HMGU` is a hypothesis of existence
only.

**Source contract.**
- The review of #555 (6176968952), item 6 (b), quoted above, its item 2 ("Do not describe the laws
  without HMGU as an unconditional total category: composition still reads all-representative
  arrowQuotientExecutionsAt, and pairing reads PairingClassesAt"), item 1 ("pair_ofRep,
  pair_fst_snd, pair_eta and isProd … establish witness independence and beta/eta using actual
  CompositeExecution and PairingExecution") and its verdict ("not an indiscriminate proliferation
  of categorical wrappers"); the review of #542 (6171532939), item 8 (iv): "If needed design a
  weaker class-level existence interface and prove compatibility when both hold; don't weaken the
  all-witness operational laws silently"; the review of #538 (6169801694), item 7: "choosing
  equivalent linear representatives may suffice for total composition on quotient classes, but not
  for existence of cuts of every original representative. Establish those claims separately"; the
  review of #551 (6175459804), item 6: "Keep the no-HMGU composite existence problem separate and
  distinguish every representative from class-level existence".
- #558: `CaseTyped.Naturals.PMCutsTargets`, `PMCuts.LinearGuards` (l. 198),
  `PMCuts.ClassExecutionsAt` (l. 420), `PMCuts.classComp` (l. 433), `PMCuts.classComposition`
  (l. 457), `PMCuts.classExecutionsNat` (l. 488), `PMCuts.classCompositionNat` (l. 510).
- The owner, `CaseTyped.ArrowQuotient`: `arrowQuotientExecutionsAt` (l. 289),
  `arrowQuotientCongrAt` (l. 307), `arrowQuotientSeparationAt` (l. 341),
  `arrowQuotientCategoryOf` (l. 430); its proofs, `CaseTyped.ArrowQuotientProofs`:
  `arrowQuotientCongr_at` (l. 349) and `arrowQuotientSeparation_at` (l. 396), with no `HMGU`.
- `CaseTyped.Naturals.Category`: `NatHom.id` (l. 448), `NatHom.comp` (l. 458),
  `natCaseArrowCategory` (l. 517), `NatHom.rel_injective` (l. 613), `NatHom.rel_id` (l. 627).
- #555: `CaseTyped.ArrowQuotientUniversal`, `InjectionsAt` (l. 184), `ProjectionsAt` (l. 214),
  `PairingsAt` (l. 225), `PairingClassesAt` (l. 233), `PairingClosureAt` (l. 241), `pair` (l. 297),
  `products` (l. 652); `CaseTyped.ProductPairing`'s `PairingExecution` (l. 433) and its existence
  under `HMGU`, `pairing_exists_execution` (l. 747); `CaseTyped.Execution`'s `IsJointRefinement`
  (l. 360).
- #538's unifier, `CaseTyped.Naturals.PMUnification`: `pmUnified_of_linear` (l. 536).

**Reading choices, where the sources leave room.**
- *The category on the classes takes statements, not data*, as the owner's does: `categoryOf`
  takes a proof of the interface and of the equations. Two proofs of each give one category, by
  proof irrelevance.
- *The identities are the owner's* (`NatHom.id`, the class of the identity star), and the objects
  and the hom-types are the owner's at N, so that the comparison under `HMGU` is an equality of the
  bundles, with nothing to transport.
- *A pairing needs both factors' guards linear* (`ClassCategory.linearPairings`): the copy's output
  `pair(x, x)` is not linear, so the guards of `f × g`, `pair` of a guard of `f` and one of `g`,
  must be, for #538's unifier.
- *The pairing on the classes is #555's* (`ArrowQuotientUniversal.pair`), chosen from existence on
  the classes; no other pairing is defined.
- *β and η are stated on the classes, through the class-level composite*; the actual cuts they go
  through exist with no `HMGU`, the projections' guards and the injections' outputs being linear.

**What is not claimed.**
- *The owner's hypothesis* `arrowQuotientExecutionsAt` at N with no `HMGU`, which stays open, and
  no pairing execution of every two representatives with no `HMGU`.
- *That the category here is the owner's with no `HMGU`*: the owner's composition reads
  `arrowQuotientExecutionsAt`; this one reads the class-level interface. They are one category
  under `HMGU` (`ClassCategory.comparison`).
- *Exponentials, distributivity or recursion*, an initial object, a natural-number object, or
  anything about dependent or higher types, identity types or univalence; and no closure of C3 or
  B1.5.
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution`, the owner's
  hypotheses, #558's interface or the statement of an existing theorem: every declaration here is
  new.

**Choice.** `ClassCategory.comp` chooses, through `PMCuts.classComp`, its representatives and an
execution by `Classical.choose`; `ClassCategory.ClassLaws`, `ClassCategory.categoryOf` and every
target mention it, or an execution (`CompositeExecution`, `PairingExecution`,
`IsJointRefinement`), and use `Classical.choice` through them.

**Ledger** (plan §4). Scope: naturals. Support, lean target, as a statement module's definitions
are: `ClassCategory.comp`, `ClassCategory.ClassLaws` and `ClassCategory.categoryOf` (G3.PM, given
S0.*, S1.wire and S3.N). Targets (kind generated, lean target until their proofs; lean proved:
all ten, proved in `CaseTyped.Naturals.ClassCategoryProofs`):
`ClassCategory.laws` and `ClassCategory.congruence` (G3.PM, given S0.*, S1.wire and S3.N: a cut
enters); `ClassCategory.comparison` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N);
`ClassCategory.linearPairings` (G3.PM, given S0.*, S1.syntax and S1.wire: a pairing enters, over
every sort signature); `ClassCategory.pairingClasses`, `ClassCategory.pairLaws`,
`ClassCategory.products`, `ClassCategory.terminalObject` and `ClassCategory.coproducts` (G3.PM,
given S0.*, S1.syntax, S1.wire and S3.N); `ClassCategory.productComparison` (G3.PM, given S0.*,
S1.syntax, S1.wire, L.hMGU and S3.N). Added after the review of #558, lean proved:
`ClassCategory.noRetraction` and `ClassCategory.notRetract` (G3.PM, given S0.*, S1.wire and S3.N:
no L.hMGU). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.PMCutsTargets`, for #558's interface and composite
(`PMCuts.ClassExecutionsAt`, `PMCuts.classComp`, `PMCuts.LinearGuards`), and through it the
category at N (`CaseTyped.Naturals.Category`: `NatHom`, `NatHom.id`, `natCaseArrowCategory`, N's
sort oracle, code and values) and the owner, and N's `liftGenSort` and `sortNat`;
`CaseTyped.Naturals.Conservativity`, for `unliftGenSort`, as #558's no-retraction statements read
it; `CaseTyped.ArrowQuotientUniversal`, for #555's statements and operations (`PairingClassesAt`,
`PairingClosureAt`, `ProjectionsAt`, `InjectionsAt`, `pair`, `fst`, `snd`, `inl`, `inr`), and
through it `PairingExecution`,
`IsJointRefinement`, `projArrow` and `injArrow`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace ClassCategory

/-! ## The category on the classes at N -/

/-- **The class-level composite at N** (support; ledger G3.PM, given S0.*, S1.wire and S3.N):
#558's `PMCuts.classComp` at a proof `hcl` of the class-level interface at N and at Lemma A at N
(`arrowQuotientLemmaA_at` at N's sort oracle, code and values), which takes no `HMGU`: the class of
an actual execution of the wired cut of chosen representatives of `p` and `q`. `p` comes first, as
in `NatHom.comp`. It uses `Classical.choice`, through `PMCuts.classComp`. -/
noncomputable abbrev comp (hcl : PMCuts.ClassExecutionsAt natSignature)
    {A B C : CaseSort natSignature.Base} (p : NatHom A B) (q : NatHom B C) : NatHom A C :=
  PMCuts.classComp hcl (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) p q

/-- **The unit and associativity equations of the class-level composite at N** (support, a
statement's shape; ledger G3.PM, given S0.*, S1.wire and S3.N): the owner's identity class
(`NatHom.id`) is a unit on both sides, and `ClassCategory.comp hcl` is associative, as equations
of `≃_c`-classes. The hypothesis of `ClassCategory.categoryOf`. -/
def ClassLaws (hcl : PMCuts.ClassExecutionsAt natSignature) : Prop :=
  (∀ (A B : CaseSort natSignature.Base) (p : NatHom A B),
      ClassCategory.comp hcl (NatHom.id A) p = p ∧ ClassCategory.comp hcl p (NatHom.id B) = p) ∧
    ∀ (A B C D : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom B C) (r : NatHom C D),
      ClassCategory.comp hcl (ClassCategory.comp hcl p q) r =
        ClassCategory.comp hcl p (ClassCategory.comp hcl q r)

/-- **The category on the classes at N, given its equations: an experimental bundle** (support;
ledger G3.PM, given S0.*, S1.wire and S3.N; the review of #555, 6176968952, item 6 (b); the review
of #558, item 4: "Bundle the same objects/Hom/id, with `classComp` as composition"): the sorts of
N's signature as objects, the owner's hom-types `ArrowQuotientHom` as arrows, the owner's identity
classes, and the class-level composite `ClassCategory.comp hcl` as composition, read as
`LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so `ClassCategory.comp hcl f g`. Its
hypotheses are a proof of the class-level interface and the unit and associativity equations. No
`HMGU`: the owner's `arrowQuotientCategoryOf` is the same record with the owner's composition,
which reads `arrowQuotientExecutionsAt`, the owner's representative-existence contract, which stays
apart and untouched. To be consolidated at the owner once the laws are proved; not a second
permanent category API. -/
noncomputable def categoryOf (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl) :
    LocalisedStellar.CategoryData where
  Obj := CaseSort natSignature.Base
  Hom := ArrowQuotientHom
  comp g f := ClassCategory.comp hcl f g
  id := ArrowQuotientHom.id (arrowQuotientIdentity_at isValue_natValue)
  id_comp f := (hl.1 _ _ f).2
  comp_id f := (hl.1 _ _ f).1
  assoc h g f := (hl.2 _ _ _ _ f g h).symm

/-! ## Item 1: composition on the classes at N, with no `HMGU` -/

/-- **The statement: the unit and associativity equations of the class-level composite at N, with
no `HMGU`** (target, proved in `CaseTyped.Naturals.ClassCategoryProofs`:
`ClassCategory.laws_holds`; ledger G3.PM, given S0.*, S1.wire and S3.N; the review of #555,
6176968952, item 6 (b)): for every proof `hcl` of the class-level interface at N,
`ClassCategory.ClassLaws hcl`
holds: the owner's identity class is a unit on both sides of `ClassCategory.comp hcl`, and it is
associative. Equalities of `≃_c`-classes. No `HMGU`, and no existence for every representative: the
interface is existence on classes. So `ClassCategory.categoryOf hcl` is a category at every such
proof. -/
def laws : Prop :=
  ∀ hcl : PMCuts.ClassExecutionsAt natSignature, ClassLaws hcl

/-- **The statement: every actual cut computes the class-level composite at N** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.congruence_holds`; ledger G3.PM, given
S0.*, S1.wire and S3.N; the review of #555, 6176968952, item 6 (b): "not a silent weakening of the
old contract"): for every proof `hcl` of the class-level interface at N, every two
representatives `f : A → B` and `g : B → C`, and every execution `E` of their wired cut, a
representative by Lemma A at N, `ClassCategory.comp hcl [f] [g]` is `E`'s class, whichever
representatives and execution the composite chose. #558's `PMCuts.classComposition`, its second
clause, at the owner's congruence at N (`arrowQuotientCongr_at`), which takes no `HMGU`. An
equality of `≃_c`-classes, for every actual cut that exists; that one exists for every two
representatives is not stated. -/
def congruence : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (A B C : CaseSort natSignature.Base)
    (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C) (E : RawConstellation signature)
    (hE : CompositeExecution 1 f.1 g.1 E),
    ClassCategory.comp hcl (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g) =
      ArrowQuotientHom.ofRep ⟨E, (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue
        A B C f g E hE).1⟩

/-- **The statement: under `HMGU`, the category on the classes is the category at N** (target,
proved in `CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.comparison_holds`; ledger G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N; the review of #542, 6171532939, item 8 (iv): "prove
compatibility when both hold"): for every proof of the class-level interface and of its
equations, and every proof of `HMGU`, `ClassCategory.categoryOf hcl hl` is
`natCaseArrowCategory hMGU`, as `LocalisedStellar.CategoryData`. Component by component: the
objects (the sorts of N's signature), the arrows (the owner's hom-types) and the identities (the
owner's identity classes) are the same by definition, and the composition is the same by #558's
`PMCuts.classCompositionNat`, its last clause. `HMGU` is the hypothesis of the category compared
with, and nothing else of it is used. -/
def comparison : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl) (hMGU : HMGU),
    categoryOf hcl hl = natCaseArrowCategory hMGU

/-! ## Item 2: pairing on the classes at N, with no `HMGU` -/

/-- **The statement: a pairing execution of every two representatives with linear guards, with no
`HMGU`** (target, proved in `CaseTyped.Naturals.ClassCategoryProofs`:
`ClassCategory.linearPairings_holds`; ledger G3.PM, given S0.*, S1.syntax and S1.wire; the review
of #555, 6176968952, item 6 (b)), over every sort signature `S` with a sort oracle, a code of its
sorts and a closed
value of each sort: for every two representatives `f : A → B` and `g : A → C` whose guards are
linear (`PMCuts.LinearGuards`), a pairing execution of `f` and `g` exists (`PairingExecution`, the
copy `Diag_A` cut against an `f × g`). #555's `pairings`, its first clause, with `HMGU` replaced by
the linear guards of both representatives: the two projections' cuts, the joint refinement and the
copy's cut each have principal solutions by #538's unifier (`pmUnified_of_linear`). Existence of an
actual execution, `IsExecution` and `IsJointRefinement` unchanged; for these representatives only,
not for every two. -/
def linearPairings : Prop :=
  ∀ S : SortSignature, SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C),
      PMCuts.LinearGuards f.1 → PMCuts.LinearGuards g.1 → ∃ P, PairingExecution 0 f.1 g.1 P

/-- **The statement: pairings on the classes at N, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.pairingClasses_holds`; ledger G3.PM, given
S0.*, S1.syntax, S1.wire and S3.N; the review of #555, 6176968952, item 6 (b): "via a proved
suitable representative existence theorem"), at N's signature:
1. *through representatives with linear guards*: every two classes `p : A → B` and `q : A → C` have
   representatives with linear guards (#558's `PMCuts.classExecutionsNat`, its first clause) and a
   pairing execution of them;
2. *so #555's interface*: `ArrowQuotientUniversal.PairingClassesAt natSignature`.
Existence on classes, not for every two representatives: #555's `PairingsAt` is not stated here.
Equalities of `≃_c`-classes. No `HMGU`. -/
def pairingClasses : Prop :=
  (∀ (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom A C),
      ∃ (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C) (P : RawConstellation signature),
        ArrowQuotientHom.ofRep f = p ∧ ArrowQuotientHom.ofRep g = q ∧ PMCuts.LinearGuards f.1 ∧
          PMCuts.LinearGuards g.1 ∧ PairingExecution 0 f.1 g.1 P) ∧
    ArrowQuotientUniversal.PairingClassesAt natSignature

/-- **The statement: the pairing on the classes at N, and its β and η through actual cuts, with no
`HMGU`** (target, proved in `CaseTyped.Naturals.ClassCategoryProofs`:
`ClassCategory.pairLaws_holds`; ledger G3.PM, given S0.*, S1.syntax, S1.wire and S3.N; the review
of #555, 6176968952, item 1: "witness independence and beta/eta using actual CompositeExecution and
PairingExecution"), at every proof of the class-level interface at N, of the projections'
membership, of existence of pairings on the classes and of their closure:
1. *the cuts exist*: every representative `h : A → B × C` has an execution of its wired cut against
   each projection, with no `HMGU`;
2. *well defined*: every actual pairing execution of any representatives `f` and `g` computes #555's
   pairing on the classes, `ArrowQuotientUniversal.pair`, whichever representatives it chose;
3. *β*: `π₁ ∘ ⟨p, q⟩ = p` and `π₂ ∘ ⟨p, q⟩ = q`, with the class-level composite;
4. *η*: `⟨π₁ ∘ h, π₂ ∘ h⟩ = h`.
Equalities of `≃_c`-classes. No `HMGU`: the existence of pairings on the classes is a hypothesis,
which `ClassCategory.pairingClasses` proves at N. -/
def pairLaws : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature)
    (hπ : ArrowQuotientUniversal.ProjectionsAt natSignature)
    (hpc : ArrowQuotientUniversal.PairingClassesAt natSignature)
    (hpk : ArrowQuotientUniversal.PairingClosureAt natSignature),
    (∀ (A B C : CaseSort natSignature.Base) (h : ArrowQuotientRep A (.prod B C)),
      (∃ E, CompositeExecution 1 h.1 (projArrow false) E) ∧
        ∃ E, CompositeExecution 1 h.1 (projArrow true) E) ∧
    (∀ (A B C : CaseSort natSignature.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C)
      (P : RawConstellation signature) (hP : PairingExecution 0 f.1 g.1 P),
      ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g) =
        ArrowQuotientHom.ofRep ⟨P, hpk A B C f g P hP⟩) ∧
    (∀ (A B C : CaseSort natSignature.Base) (p : NatHom A B) (q : NatHom A C),
      ClassCategory.comp hcl (ArrowQuotientUniversal.pair hpc hpk p q)
          (ArrowQuotientUniversal.fst hπ B C) = p ∧
        ClassCategory.comp hcl (ArrowQuotientUniversal.pair hpc hpk p q)
          (ArrowQuotientUniversal.snd hπ B C) = q) ∧
    ∀ (A B C : CaseSort natSignature.Base) (h : NatHom A (.prod B C)),
      ArrowQuotientUniversal.pair hpc hpk
          (ClassCategory.comp hcl h (ArrowQuotientUniversal.fst hπ B C))
          (ClassCategory.comp hcl h (ArrowQuotientUniversal.snd hπ B C)) = h

/-- **The statement: `B × C` is a product in the category on the classes at N** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.products_holds`; ledger G3.PM, given S0.*,
S1.syntax, S1.wire and S3.N; the review of #555, 6176968952, item 6 (b)), at
every proof of the class-level interface at N and of its equations, of the projections' membership,
and with pairings on the classes: `LocalisedStellar.CategoryData`'s `IsProd` of the projections'
classes in `ClassCategory.categoryOf hcl hl`, with every sort of N's signature a test object. The
mediating class is #555's pairing on the classes. No `HMGU`: the existence of pairings on the
classes is the hypothesis, as in #555's `products`; with `ClassCategory.pairingClasses` it holds at
N. -/
def products : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl)
    (hπ : ArrowQuotientUniversal.ProjectionsAt natSignature),
    ArrowQuotientUniversal.PairingClassesAt natSignature →
    ∀ B C : CaseSort natSignature.Base,
      (categoryOf hcl hl).IsProd (fun _ => True) (ArrowQuotientUniversal.fst hπ B C)
        (ArrowQuotientUniversal.snd hπ B C)

/-- **The statement: under `HMGU`, the product is the category at N's, and productsNat's mediating
arrow is the pairing** (target, proved in `CaseTyped.Naturals.ClassCategoryProofs`:
`ClassCategory.productComparison_holds`; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N; the review of #542, 6171532939, item 8 (iv): "prove compatibility when both hold"):
1. *under `HMGU`*: `B × C` with the projections is a product in `ClassCategory.categoryOf hcl hl`
   exactly when it is one in `natCaseArrowCategory hMGU`, #555's category at N;
2. *the joint refinement*: for every two representatives `f` and `g` and every joint refinement
   `h` of them (`IsJointRefinement`, the mediating arrow of `Naturals.productsNat`, which exists
   under `HMGU`), `h` is a representative, and its class is the pairing class
   `ArrowQuotientUniversal.pair [f] [g]`, at every proof of what the pairing reads.
Equalities of `≃_c`-classes, and an equivalence of two universal properties. `HMGU` enters the
first clause only, as the hypothesis of the category compared with. -/
def productComparison : Prop :=
  (∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl) (hMGU : HMGU)
      (hπ : ArrowQuotientUniversal.ProjectionsAt natSignature) (B C : CaseSort natSignature.Base),
      (categoryOf hcl hl).IsProd (fun _ => True) (ArrowQuotientUniversal.fst hπ B C)
          (ArrowQuotientUniversal.snd hπ B C) ↔
        (natCaseArrowCategory hMGU).IsProd (fun _ => True) (ArrowQuotientUniversal.fst hπ B C)
          (ArrowQuotientUniversal.snd hπ B C)) ∧
    ∀ (hpc : ArrowQuotientUniversal.PairingClassesAt natSignature)
      (hpk : ArrowQuotientUniversal.PairingClosureAt natSignature)
      (A B C : CaseSort natSignature.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C)
      (h : RawConstellation signature),
      IsJointRefinement (rootSite 0) (rootSite 1) (rootSite 1) (rootSite 1) f.1 g.1 h →
        ∃ hh : CaseArrow (arrowQuotientTyping A (.prod B C)) 0 1 h,
          ArrowQuotientUniversal.pair hpc hpk (ArrowQuotientHom.ofRep f)
            (ArrowQuotientHom.ofRep g) = ArrowQuotientHom.ofRep ⟨h, hh⟩

/-! ## Item 3: the terminal object and coproducts there -/

/-- **The statement: `1` is terminal in the category on the classes at N** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.terminalObject_holds`; ledger G3.PM, given
S0.*, S1.syntax, S1.wire and S3.N), at every proof of the class-level interface at N and of
its equations: `LocalisedStellar.CategoryData`'s `IsTerminal`, with every sort of N's signature a
test object. No `HMGU`: the hom-types read none, and `IsTerminal` reads no composite. -/
def terminalObject : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl),
    (categoryOf hcl hl).IsTerminal (fun _ => True) .one

/-- **The statement: `B + C` is a coproduct in the category on the classes at N** (target, proved
in `CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.coproducts_holds`; ledger G3.PM, given
S0.*, S1.syntax, S1.wire and S3.N), at every proof of the class-level interface at N
and of its equations, and of the injections' membership:
1. *the cuts exist*: every representative `h : B + C → A` has an execution of its wired cut against
   each injection on its left, with no `HMGU`;
2. `LocalisedStellar.CategoryData`'s `IsCoprod` of the injections' classes in
   `ClassCategory.categoryOf hcl hl`, with every sort of N's signature a test object. The mediating
   class is #555's copairing, written out, with no execution.
No `HMGU`. -/
def coproducts : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl)
    (hj : ArrowQuotientUniversal.InjectionsAt natSignature),
    (∀ (A B C : CaseSort natSignature.Base) (h : ArrowQuotientRep (.sum B C) A),
      (∃ E, CompositeExecution 1 (injArrow false) h.1 E) ∧
        ∃ E, CompositeExecution 1 (injArrow true) h.1 E) ∧
    ∀ B C : CaseSort natSignature.Base,
      (categoryOf hcl hl).IsCoprod (fun _ => True) (ArrowQuotientUniversal.inl hj B C)
        (ArrowQuotientUniversal.inr hj B C)

/-! ## After items 1 and 2: #558's no-retraction results in the bundle, with no `HMGU`

The review of #558 (c7391521504), item 4: "Then lift the embedding/no-retraction and other
categorical results where their only HMGU dependency is composition." #558's two categorical
statements take `HMGU` for the composition of `natCaseArrowCategory hMGU` only; here they are
restated in `ClassCategory.categoryOf`, whose composition takes none. The originals are unchanged.
-/

/-- **The statement: no arrow from a sort with a base sort into a lifted generated type has a
retraction, in the category on the classes at N, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.noRetraction_holds`; ledger G3.PM, given
S0.*, S1.wire and S3.N; the review of #558, c7391521504, item 4; the review of #547, 6173651145,
item 2): #558's `PMCuts.generatedEmbeddingNoRetraction`, restated in the bundle: at every proof of
the class-level interface at N and of its equations, for every sort `τ` of N's signature in which a
base sort occurs (`unliftGenSort natSignature τ = none`; `N` is one), every generated type `A` and
every arrow `θ : τ → liftGenSort natSignature A`, no arrow `r` back has `r ∘ θ = 1_τ`. An equality
of `≃_c`-classes, refuted. No `HMGU`: the composite `r ∘ θ` is the class-level one. -/
def noRetraction : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl)
    (τ : CaseSort natSignature.Base), unliftGenSort natSignature τ = none →
    ∀ (A : CaseSort genSignature.Base)
      (θ : (categoryOf hcl hl).Hom τ (liftGenSort natSignature A)),
      ¬ ∃ r : (categoryOf hcl hl).Hom (liftGenSort natSignature A) τ,
        (categoryOf hcl hl).comp r θ = (categoryOf hcl hl).id τ

/-- **The statement: `N` is a retract of no lifted generated type, and of no object isomorphic to
one, in the category on the classes at N, with no `HMGU`** (target, proved in
`CaseTyped.Naturals.ClassCategoryProofs`: `ClassCategory.notRetract_holds`; ledger G3.PM, given
S0.*, S1.wire and S3.N; the review of #558, c7391521504, item 4; the review of #547, 6173651145,
item 2):
#558's `PMCuts.generatedEmbeddingNotRetract`, restated in the bundle, at every proof of the
class-level interface at N and of its equations:
1. *the image*: for every generated type `x`, no arrows `s : N → liftGenSort natSignature x` and
   `r` back have `r ∘ s = 1_N`;
2. *the essential image*: for every object `Y` isomorphic to some `liftGenSort natSignature x`, no
   arrows `s : N → Y` and `r : Y → N` have `r ∘ s = 1_N`.
The original reads the image as the objects `b x` of the bundled transfer
`arrowQuotientGeneratedTransfer hMGU`, which are these lifts by definition; the transfer itself,
whose composition on the generated side takes `HMGU` too, is not restated. Equalities of
`≃_c`-classes, refuted. No `HMGU`. -/
def notRetract : Prop :=
  ∀ (hcl : PMCuts.ClassExecutionsAt natSignature) (hl : ClassLaws hcl),
    (∀ (x : CaseSort genSignature.Base)
        (s : (categoryOf hcl hl).Hom sortNat (liftGenSort natSignature x))
        (r : (categoryOf hcl hl).Hom (liftGenSort natSignature x) sortNat),
        (categoryOf hcl hl).comp r s ≠ (categoryOf hcl hl).id sortNat) ∧
      ∀ (Y : (categoryOf hcl hl).Obj) (x : CaseSort genSignature.Base)
        (θ : (categoryOf hcl hl).Hom (liftGenSort natSignature x) Y),
        (categoryOf hcl hl).IsIso θ →
        ∀ (s : (categoryOf hcl hl).Hom sortNat Y) (r : (categoryOf hcl hl).Hom Y sortNat),
          (categoryOf hcl hl).comp r s ≠ (categoryOf hcl hl).id sortNat

end ClassCategory

end TranscendentalSyntax.MLL.CaseTyped.Naturals
