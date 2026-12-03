import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.TerminalObject
import Experiments.CaseTyped.Coproducts
import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.ProductPairing
import Experiments.CaseTyped.ProductUniversal
import Experiments.CaseTyped.GeneratedEmbeddingTargets

/-!
# R_c⁺: the terminal object, binary products and binary coproducts at the quotient owner, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, the universal
properties that the review of #551 sets next (6175459804, item 6: "Implement terminal, product and
coproduct at the generic owner, against arbitrary S-sorted objects, not just lifted finite ones;
establish existence, typing/membership separately from determinacy, and beta/eta on quotient
classes via actual cuts. Prove the embedding preserves the universal structures against arbitrary
target objects, not merely via full faithfulness. Keep the no-HMGU composite existence problem
separate and distinguish every representative from class-level existence"), as the review of #548
asked first (6173764333, item 6: "make terminal/product/coproduct constructions genuinely
signature-general before instantiating them at generated types and N"). The owner is
`CaseTyped.ArrowQuotient`'s: the `≃_c`-classes of the case-defined arrows at the fixed typing over a
sort signature `S`, with the raw signature of terms fixed, and composition by execution. It is one
typed category built from interaction, not the unique or a logically prior calculus. Statement
first: this module holds the definitions and every target as a `def … : Prop`, **with no proof but
those a definition needs**. The statements were committed before any proof; the fifteen targets
are now proved, each in full: thirteen in `CaseTyped.ArrowQuotientUniversalProofs`, and
`preservation` and `generated` in `CaseTyped.ArrowQuotientUniversalInstances`. P3's targets at N
(`Naturals.terminalNat`, `Naturals.coproductsNat`, `Naturals.productsNat`) are proved from them,
as stated, in `CaseTyped.Naturals.ArrowQuotientUniversalInstances`.

**What it defines**, over a sort signature `S`.
- *What the classes read*, each a statement at the fixed typing, as the owner's operations read
  its seven: the arrow `A → 1` is a representative at every sort (`ToUnitAt`); so are the two
  injections (`InjectionsAt`) and the two projections (`ProjectionsAt`); every copairing of two
  representatives is one (`CopairingsAt`), and copairings of `≃_c` representatives are `≃_c`
  (`CopairCongrAt`); every pairing execution of two representatives is one (`PairingClosureAt`).
- *The existence of pairings, in two statements*: for every representative of `f` and of `g`, a
  pairing execution exists (`PairingsAt`); every two classes have a pairing execution of some of
  their representatives (`PairingClassesAt`). The first gives the second; pairing on the classes
  reads the second only.
- *The operations on the classes*: the class of the arrow `A → 1` (`toUnit`); the injections'
  and the projections' classes (`inl`, `inr`, `fst`, `snd`); copairing, the class of the written-out
  copairing of two representatives (`copairRep`, `copair`), well defined by `CopairCongrAt`; and
  pairing, the class of a pairing execution chosen from `PairingClassesAt` (`pair`).

**What it states.** Each is a target, proved as `X_holds`.
- *The terminal object* (`terminalArrow`, `terminalUnique`, `terminalObject`): the arrow `A → 1`
  at every sort of `S`, its typing and membership, its determinacy and its relation apart; every
  R_c-shaped member of `⊢ A^⊥, 1`, determinate or not, is `≃_c` to it; every class `A → 1` is its
  class; every actual cut into `1` is `≃_c` to it, and so is every composite of classes; and `1`
  is terminal in the owner's category, relative to every object.
- *Binary coproducts* (`injections`, `copairings`, `copairLaws`, `coproducts`): the injections;
  the copairing's existence, its typing and relation, its membership, its determinacy and witness
  independence, each apart; β and η on representatives, for every actual cut and every copairing,
  and on the classes through the owner's composition; and `B + C` is a coproduct in the owner's
  category, relative to every object.
- *Binary products* (`projections`, `pairings`, `jointRefinements`, `pairLaws`, `products`): the
  projections; the pairing's existence for every representative under `HMGU`, existence on the
  classes from it, its typing, membership and relation, its determinacy, and witness independence,
  each apart; TFb's joint refinement, the pairing that `Naturals.productsNat` names, against the
  pairing by execution; β and η on representatives and on the classes; and `B × C` is a product in
  the owner's category, relative to every object.
- *With principal unifiers* (`category`): `arrowQuotientCategory O K hd hMGU` has the three.
- *Preservation by the embedding of the generated types* (`preservation`): it sends the arrow
  `A → 1`, the injections, the projections, copairing and pairing to the same constructions at `S`,
  and the images of `1`, of `B + C` and of `B × C` are terminal, a coproduct and a product in the
  owner's category at `S`, relative to every object of it, not only the lifted ones.
- *At the generated types* (`generated`): the constructions at `genSignature` are `CaseHom`'s.

**Which hypothesis each statement takes.** A closed value of each sort (`d`), for typing and
membership, as IC6 asks inhabited sorts; a sort oracle, for D1-b (`≃_c` is equality of the
relations); a code of the sorts, for the closure of pairing executions, as the base's pairing
lemmas take one. `HMGU` is a hypothesis of existence only: of composite executions, which the
operations and the laws on the classes take as the owner's `arrowQuotientExecutionsAt`, and of
pairing executions (`pairings`, `jointRefinements`, `category`). No law about supplied executions
takes it. The existence of composites with no `HMGU` is a separate problem, not stated here: the
statements on classes take `arrowQuotientExecutionsAt`, which quantifies over every
representative, and a class-level existence interface for composites would replace it there.

**Which equality.** Equalities of classes, in the owner's hom-types (`ArrowQuotientHom`); `≃_c` of
representatives at the location of `⊢ A^⊥, B` (`EquivC`); equalities of relations between closed
terms (`arrowQuotientRel`); and the universal properties of `LocalisedStellar.CategoryData`
(`IsTerminal`, `IsCoprod`, `IsProd`), whose equations are of classes.

**Source contract.** The reviews above: #551 (6175459804), item 6; #548 (6173764333), item 6
("Retain actual-cut beta/eta and the distinction between membership and determinacy. Pursue
HMGU-free existence separately: linear representatives may give class-level existence, not
necessarily the current all-representative existence proposition. Do not silently weaken the
latter"); #542 (6171532939), item 6 ("Prove preservation against the full target domain using
signature-general constructors, rather than infer it just from full faithfulness") and item 8.
IK's report, ll. 329–334: "A × B is a product, with π_i and ⟨f, g⟩ the joint refinement; A + B is a
coproduct, with [f, g]; 1 is terminal … existence by membership (A1); β by execution ([f, g]∘inl
~ps f, and π_i∘⟨f, g⟩ ≃_c f_i); uniqueness by S"; l. 445, "M_c^gen is the full subcategory of M_c^N
on the finite types"; TFb's record 7230026267 §2, ll. 57–59: "The universal properties: product,
coproduct, terminal 1. Existence is by membership, and uniqueness by separation. The constructions
themselves (projections, pairing, injections, copairing, !) are written down as syntax, so they
are supplied". Read-only in the Gate 0 notes (reports/IK-final-report.md). The constructions are
the generated types' (`CaseTyped.TerminalObject`, `CaseTyped.Coproducts`,
`CaseTyped.ProductPairing`, `CaseTyped.ProductUniversal`), with the sort signature as a parameter.

**What is not claimed.**
- *An initial object*: none exists in this inhabited regime (`arrowQuotientNoInitial`). Nor
  exponentials, distributivity, a monoidal or Markov-category structure, or limits beyond these
  three.
- *A categorical equivalence*: the embedding of the generated types is full and faithful
  (`arrowQuotientLiftClasses`), and full faithfulness gives no universality against new objects;
  preservation here is proved in the target category, against all its objects.
- *That composites or pairings exist with no `HMGU`*, or that the owner is the unique or a
  logically prior calculus.
- *A universal property among all the members of `⊢ A^⊥, B`*: the hom-types are the classes of the
  case-defined arrows. Laws on members are laws of a construction, not a category of members.
- *β up to `~ps`*, as the sources write it: only `≃_c`.
- *Anything at a signature with an uninhabited sort*, or about dependent or higher types, identity
  types or univalence.

**Reading choices.**
- *Statements, not data*, as the owner's: an operation takes the statements at the fixed typing
  that it reads, so that two choices of a sort oracle, a code or values give one operation.
- *Copairing is written out* (`copairing`), no execution and no choice: its class is the owner's
  copairing. *Pairing is chosen* from existence on the classes, `PairingClassesAt`, the weaker of
  the two existence statements; every actual pairing execution of any representatives computes the
  same class (proved).
- *The parts of a construction are clauses apart*: existence; typing and membership (R_c-shaped
  and a member of the arrows' sequent), for R_c-shaped members, with no determinacy asked; and
  determinacy, from determinate operands. Case-definedness is their conjunction.
- *Test objects*: `fun _ => True`, every sort of `S`, in `IsTerminal`, `IsCoprod` and `IsProd`.
- *η is stated for case-defined arrows*, the hom-types' representatives; β and η on
  representatives quantify over every actual cut, so that they hold whichever execution the
  composition chose.
- *Preservation reads the embedding's map on classes* (`arrowQuotientLift`), at every proof of
  the two statements it reads, and the owner's category at `S` at every proof of its hypotheses.

**Choice.** By the axiom probe, choice-free: `ToUnitAt`, `InjectionsAt`, `CopairingsAt`,
`CopairCongrAt`, `ProjectionsAt`, `toUnit`, `inl`, `inr`, `copairRep`, `copair`, `fst`, `snd`, and
the targets `terminalArrow`, `injections`, `copairings` and `projections`, which mention no
execution. `PairingsAt`, `PairingClassesAt` and `PairingClosureAt` mention `PairingExecution`, and
the other targets `CompositeExecution`, `PairingExecution` or `IsJointRefinement`, which use it, as
the owner's statements do; `pair` chooses a pairing execution by `Classical.choose`.

**Ledger** (plan §4). Scope: base. Support, definitions of a specification (lean target):
`ToUnitAt`, `InjectionsAt`, `CopairingsAt`, `CopairCongrAt`, `ProjectionsAt`, `PairingsAt`,
`PairingClassesAt`, `PairingClosureAt`, `toUnit`, `inl`, `inr`, `fst` and `snd` (G1.comp);
`copairRep` and `copair` (G1.comp, given S0.* and S1.syntax); `pair` (G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU, the existence of pairings being its hypothesis). Targets (generated,
lean proved, each by its `X_holds`): `terminalArrow`, `injections`, `copairings` and `projections`
(G1.comp, given S0.* and S1.syntax); `terminalUnique`, `terminalObject`, `copairLaws`, `coproducts`,
`pairLaws` and `products` (G1.comp, given S0.*, S1.syntax and S1.wire); `pairings`,
`jointRefinements`, `category` and `generated` (G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU); `preservation` (G3.PM, given S0.*, S1.syntax and S1.wire).

**Imports.** `CaseTyped.ArrowQuotientProofs`, for the owner and `arrowQuotientCategory`;
`CaseTyped.TerminalObject`, for `toUnitArrow` and `CaseHom.toUnit`; `CaseTyped.Coproducts`, for
`injArrow`, `CopairOf`, `copairing`, `copairOf_copairing` and `CaseHom.inl`, `CaseHom.inr`,
`CaseHom.copair`; `CaseTyped.ProductExecutions`, for `projArrow`; `CaseTyped.ProductPairing`, for
`PairingExecution`; `CaseTyped.ProductUniversal`, for `CaseHom.fst`, `CaseHom.snd`, `CaseHom.pair`;
`CaseTyped.GeneratedEmbeddingTargets`, for the embedding (`arrowQuotientLift`,
`arrowQuotientLiftArrowsAt`, `arrowQuotientLiftEquivCAt`). No module of an extension and no
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ArrowQuotientUniversal

/-! ## What the classes read

Statements at the fixed typing, over a sort signature `S`, as the owner's seven are: the
operations take them, and the targets say from what each holds. -/

/-- **The arrow `A → 1` is a representative at every sort of `S`** (support, a statement's shape;
ledger G1.comp): `toUnitArrow = [+(0)(x), −(1)(⋆)]` is a case-defined arrow `A → 1` at the fixed
typing. It holds over a signature with a closed value of each sort (`terminalArrow`). No choice. -/
def ToUnitAt (S : SortSignature) : Prop :=
  ∀ A : CaseSort S.Base, CaseArrow (arrowQuotientTyping A .one) 0 1 toUnitArrow

/-- **The two injections are representatives at every pair of sorts of `S`** (support, a
statement's shape; ledger G1.comp): `ι₁ = [+(0)(x), −(1)(inl x)] : B → B + C` and
`ι₂ = [+(0)(x), −(1)(inr x)] : C → B + C` are case-defined at the fixed typing. It holds over a
signature with a closed value of each sort (`injections`). No choice. -/
def InjectionsAt (S : SortSignature) : Prop :=
  ∀ B C : CaseSort S.Base,
    CaseArrow (arrowQuotientTyping B (.sum B C)) 0 1 (injArrow false) ∧
      CaseArrow (arrowQuotientTyping C (.sum B C)) 0 1 (injArrow true)

/-- **Every copairing of two representatives is a representative** (support, a statement's shape;
ledger G1.comp): for representatives `f : B → A` and `g : C → A`, every `F` that is a copairing
`[f, g]` (`CopairOf`, the stars of `f` with their guards under `inl` beside those of `g` under
`inr`) is a case-defined arrow `B + C → A`. It holds over a signature with a closed value of each
sort (`copairings`). No choice. -/
def CopairingsAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep B A) (g : ArrowQuotientRep C A)
    (F : RawConstellation signature), CopairOf (rootSite 0) f.1 g.1 F →
      CaseArrow (arrowQuotientTyping (.sum B C) A) 0 1 F

/-- **Copairings of `≃_c` representatives are `≃_c`** (support, a statement's shape; ledger
G1.comp): witness independence, for every copairing of each pair, whatever its indexing. It makes
copairing on the classes well defined. It holds over a signature with a sort oracle and a closed
value of each sort (`copairings`). No choice. -/
def CopairCongrAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f f' : ArrowQuotientRep B A) (g g' : ArrowQuotientRep C A),
    EquivC (arrowLocation (arrowQuotientTyping B A) 0 1) f.1 f'.1 →
    EquivC (arrowLocation (arrowQuotientTyping C A) 0 1) g.1 g'.1 →
    ∀ F F', CopairOf (rootSite 0) f.1 g.1 F → CopairOf (rootSite 0) f'.1 g'.1 F' →
      EquivC (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) F F'

/-- **The two projections are representatives at every pair of sorts of `S`** (support, a
statement's shape; ledger G1.comp): `π₁ = [+(0)(pair(x, y)), −(1)(x)] : B × C → B` and
`π₂ = [+(0)(pair(x, y)), −(1)(y)] : B × C → C` (`projArrow`) are case-defined at the fixed typing.
It holds over a signature with a closed value of each sort (`projections`). No choice. -/
def ProjectionsAt (S : SortSignature) : Prop :=
  ∀ B C : CaseSort S.Base,
    CaseArrow (arrowQuotientTyping (.prod B C) B) 0 1 (projArrow false) ∧
      CaseArrow (arrowQuotientTyping (.prod B C) C) 0 1 (projArrow true)

/-- **Pairings exist, for every representative** (support, a statement's shape; ledger G1.comp):
for every representative `f : A → B` and every representative `g : A → C`, a pairing execution
exists (`PairingExecution`: the copy `Diag_A` cut against an `f × g`). `HMGU` gives it, with a sort
oracle, a code and values (`pairings`). It quantifies over every representative, as the owner's
`arrowQuotientExecutionsAt` does: existence for some representatives of each class is
`PairingClassesAt`, which it gives. -/
def PairingsAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C),
    ∃ P, PairingExecution 0 f.1 g.1 P

/-- **Pairings exist, on the classes** (support, a statement's shape; ledger G1.comp): every class
`p : A → B` and every class `q : A → C` have representatives `f` and `g` with a pairing execution.
Existence on the classes, which pairing on the classes reads: `PairingsAt` gives it (`pairings`);
the converse is not stated. -/
def PairingClassesAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom A C),
    ∃ P, ∃ (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C),
      ArrowQuotientHom.ofRep f = p ∧ ArrowQuotientHom.ofRep g = q ∧ PairingExecution 0 f.1 g.1 P

/-- **Every pairing execution of two representatives is a representative** (support, a statement's
shape; ledger G1.comp): closure, about supplied executions, so with no `HMGU`. It holds over a
signature with a sort oracle, a code of its sorts and a closed value of each sort (`pairings`). -/
def PairingClosureAt (S : SortSignature) : Prop :=
  ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C)
    (P : RawConstellation signature), PairingExecution 0 f.1 g.1 P →
      CaseArrow (arrowQuotientTyping A (.prod B C)) 0 1 P

/-! ## The operations on the classes, each from the statements it reads -/

section Operations

variable {S : SortSignature}

/-- **The class of the arrow `A → 1`** (support; ledger G1.comp): that of `toUnitArrow`, given that
it is a representative. No choice. -/
def toUnit (hT : ToUnitAt S) (A : CaseSort S.Base) : ArrowQuotientHom A .one :=
  ArrowQuotientHom.ofRep ⟨toUnitArrow, hT A⟩

/-- **The first injection's class** (support; ledger G1.comp): that of `ι₁`. No choice. -/
def inl (hj : InjectionsAt S) (B C : CaseSort S.Base) : ArrowQuotientHom B (.sum B C) :=
  ArrowQuotientHom.ofRep ⟨injArrow false, (hj B C).1⟩

/-- **The second injection's class** (support; ledger G1.comp): that of `ι₂`. No choice. -/
def inr (hj : InjectionsAt S) (B C : CaseSort S.Base) : ArrowQuotientHom C (.sum B C) :=
  ArrowQuotientHom.ofRep ⟨injArrow true, (hj B C).2⟩

/-- **The written-out copairing of two representatives, as a representative** (support; ledger
G1.comp, given S0.* and S1.syntax): `copairing (0, []) f g`, which is a copairing
(`copairOf_copairing`), so a representative by `CopairingsAt S`. No unifier, no `HMGU` and no
choice. -/
def copairRep (hk : CopairingsAt S) {A B C : CaseSort S.Base} (f : ArrowQuotientRep B A)
    (g : ArrowQuotientRep C A) : ArrowQuotientRep (.sum B C) A :=
  ⟨copairing (rootSite 0) f.1 g.1, hk A B C f g _ (copairOf_copairing (rootSite 0) f.1 g.1)⟩

/-- **Copairing on the classes** (support; ledger G1.comp, given S0.* and S1.syntax): the class of
the written-out copairing of two representatives, the same for all representatives by
`CopairCongrAt S`. It takes no `HMGU`:
the copairing is no execution. No choice. -/
def copair (hk : CopairingsAt S) (hkc : CopairCongrAt S) {A B C : CaseSort S.Base} :
    ArrowQuotientHom B A → ArrowQuotientHom C A → ArrowQuotientHom (.sum B C) A :=
  Quotient.lift₂ (fun f g => ArrowQuotientHom.ofRep (copairRep hk f g)) fun f g f' g' hf hg =>
    Quotient.sound (hkc A B C f f' g g' hf hg _ _ (copairOf_copairing (rootSite 0) f.1 g.1)
      (copairOf_copairing (rootSite 0) f'.1 g'.1))

/-- **The first projection's class** (support; ledger G1.comp): that of `π₁`. No choice. -/
def fst (hπ : ProjectionsAt S) (B C : CaseSort S.Base) : ArrowQuotientHom (.prod B C) B :=
  ArrowQuotientHom.ofRep ⟨projArrow false, (hπ B C).1⟩

/-- **The second projection's class** (support; ledger G1.comp): that of `π₂`. No choice. -/
def snd (hπ : ProjectionsAt S) (B C : CaseSort S.Base) : ArrowQuotientHom (.prod B C) C :=
  ArrowQuotientHom.ofRep ⟨projArrow true, (hπ B C).2⟩

/-- **Pairing on the classes, chosen from existence on the classes** (support; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU, the existence of pairings being its hypothesis): the
class of a pairing execution of some representatives of `p` and `q`, chosen by
`Classical.choose` from `PairingClassesAt S`, a representative by `PairingClosureAt S`. No
`Quotient.lift`: the choice is made on the classes. Every actual pairing execution of any of their
representatives lies in this class (`pairings`, `pairLaws`). -/
noncomputable def pair (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    {A B C : CaseSort S.Base} (p : ArrowQuotientHom A B) (q : ArrowQuotientHom A C) :
    ArrowQuotientHom A (.prod B C) :=
  ArrowQuotientHom.ofRep ⟨Classical.choose (hpc A B C p q), by
    obtain ⟨f, g, -, -, hP⟩ := Classical.choose_spec (hpc A B C p q)
    exact hpk A B C f g _ hP⟩

end Operations

/-! ## The targets: the terminal object -/

/-- **The statement: the arrow `A → 1`, its parts apart** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `terminalArrow_holds`; ledger G1.comp, given S0.* and
S1.syntax; TFb record 7230026267 §2, l. 58, "Existence is by membership"; IK report l. 332), over
every sort signature with a closed value of each sort, at every sort `A`:
1. *typing and membership*: `toUnitArrow` is R_c-shaped at `⊢ A^⊥, 1` and a member of it;
2. *determinacy*, apart: it is literally determinate;
3. *so it is a representative* (`ToUnitAt S`): the class `toUnit` exists;
4. *its relation* relates every closed value of `A` to `⋆`, and nothing else: an equality of
   relations.

No sort oracle and no `HMGU`: no composite enters. -/
def terminalArrow : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (∀ A : CaseSort S.Base,
      RcShaped (arrowQuotientTyping A .one) (arrowPlacement 0 1) toUnitArrow ∧
        arrowSequent (arrowQuotientTyping A .one) 0 1 toUnitArrow) ∧
    (∀ A : CaseSort S.Base, Determinate (arrowLocation (arrowQuotientTyping A .one) 0 1)
      (arrowPlacement 0 1) toUnitArrow) ∧
    ToUnitAt S ∧
    ∀ (A : CaseSort S.Base) (x y : Term signature),
      arrowQuotientRel A .one toUnitArrow x y ↔ IsValue S A x ∧ y = unitTerm

/-- **The statement: uniqueness into `1`, on representatives and on classes, and through actual
cuts** (target, proved in `CaseTyped.ArrowQuotientUniversalProofs`: `terminalUnique_holds`; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; TS record 7229504670, l. 27: "f ≃_c g iff f̄ = ḡ. Hence
1 is terminal"; IK report l. 334, "uniqueness by S"), over every sort signature with a sort oracle
and a closed value of each sort:
1. *every R_c-shaped member* `g` of `⊢ A^⊥, 1`, determinate or not, is `≃_c` to `toUnitArrow`;
2. *every class* `A → 1` is `toUnit hT A`: an equality of classes;
3. *every actual cut into `1`*: for a representative `f : A → B` and every execution `E` of the
   wired cut of `f` against the arrow `B → 1`, `E ≃_c toUnitArrow` at `⊢ A^⊥, 1`, given Lemma A at
   the fixed typing; no `HMGU`, the execution being supplied;
4. *composites of classes*: `!_B ∘ p = !_A`, through the owner's composition, at every proof of
   the statements that it reads; the existence of composites is among them, `HMGU` gives it. -/
def terminalUnique : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    (∀ (A : CaseSort S.Base) (g : RawConstellation signature),
      RcShaped (arrowQuotientTyping A .one) (arrowPlacement 0 1) g →
      arrowSequent (arrowQuotientTyping A .one) 0 1 g →
        EquivC (arrowLocation (arrowQuotientTyping A .one) 0 1) g toUnitArrow) ∧
    (∀ (hT : ToUnitAt S) (A : CaseSort S.Base) (p : ArrowQuotientHom A .one), p = toUnit hT A) ∧
    (arrowQuotientLemmaAAt S → ∀ (A B : CaseSort S.Base) (f : ArrowQuotientRep A B)
        (E : RawConstellation signature), CompositeExecution 1 f.1 toUnitArrow E →
      EquivC (arrowLocation (arrowQuotientTyping A .one) 0 1) E toUnitArrow) ∧
    ∀ (hT : ToUnitAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
      (hc : arrowQuotientCongrAt S) (A B : CaseSort S.Base) (p : ArrowQuotientHom A B),
      ArrowQuotientHom.comp hex hA hc p (toUnit hT B) = toUnit hT A

/-- **The statement: `1` is a terminal object of the owner's category, relative to every object**
(target, proved in `CaseTyped.ArrowQuotientUniversalProofs`: `terminalObject_holds`; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 57; IK report l. 332, "1 is
terminal"), over every sort signature with a sort oracle and a closed value of each sort, at every
proof of the hypotheses of `arrowQuotientCategoryOf`: `LocalisedStellar.CategoryData`'s `IsTerminal`
with every sort of `S` a test object. No `HMGU` is an argument: the hom-types read none, and the
category's hypotheses hold the existence of composites. -/
def terminalObject : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc),
      (arrowQuotientCategoryOf hι hex hA hc hl).IsTerminal (fun _ => True) .one

/-! ## The targets: binary coproducts -/

/-- **The statement: the injections, their parts apart** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `injections_holds`; ledger G1.comp, given S0.* and
S1.syntax; TFb record 7230026267 §2, l. 59), over every sort signature with a closed value of each
sort, at every two sorts `B` and `C`:
1. *typing and membership*: `ι₁` is R_c-shaped at `⊢ B^⊥, B + C` and a member of it, and `ι₂` at
   `⊢ C^⊥, B + C`;
2. *determinacy*, apart: both are literally determinate;
3. *so they are representatives* (`InjectionsAt S`);
4. *their relations*: `ι₁` relates every closed value `x` of `B` to `inl x` and nothing else, and
   `ι₂` every closed value of `C` to `inr x`: equalities of relations. -/
def injections : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (∀ B C : CaseSort S.Base,
      (RcShaped (arrowQuotientTyping B (.sum B C)) (arrowPlacement 0 1) (injArrow false) ∧
        arrowSequent (arrowQuotientTyping B (.sum B C)) 0 1 (injArrow false)) ∧
      (RcShaped (arrowQuotientTyping C (.sum B C)) (arrowPlacement 0 1) (injArrow true) ∧
        arrowSequent (arrowQuotientTyping C (.sum B C)) 0 1 (injArrow true))) ∧
    (∀ B C : CaseSort S.Base,
      Determinate (arrowLocation (arrowQuotientTyping B (.sum B C)) 0 1) (arrowPlacement 0 1)
          (injArrow false) ∧
        Determinate (arrowLocation (arrowQuotientTyping C (.sum B C)) 0 1) (arrowPlacement 0 1)
          (injArrow true)) ∧
    InjectionsAt S ∧
    ∀ (B C : CaseSort S.Base) (x y : Term signature),
      (arrowQuotientRel B (.sum B C) (injArrow false) x y ↔ IsValue S B x ∧ y = inlTerm x) ∧
        (arrowQuotientRel C (.sum B C) (injArrow true) x y ↔ IsValue S C x ∧ y = inrTerm x)

/-- **The statement: the copairing, its parts apart** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `copairings_holds`; ledger G1.comp, given S0.* and
S1.syntax; TFb record 7230026267 §2, l. 49, "C(A+B, C) ≅ C(A, C) × C(B, C) by copairing, unique up
to ≃_c"; IK report l. 331), over every sort signature:
1. *existence*: any two constellations have a copairing, with no hypothesis, no unifier and no
   `HMGU`;
2. *typing and relation*: for per-star arrows `f : B → A` and `g : C → A`, every copairing is a
   per-star arrow `B + C → A`, relating `inl u` to what `f` relates `u` to and `inr u` to what `g`
   relates `u` to, and nothing else: an equality of relations;
3. *membership*, with a closed value of each sort: for R_c-shaped members `f` and `g`, every
   copairing is R_c-shaped and a member of `⊢ (B + C)^⊥, A`; determinacy is neither asked nor
   given;
4. *determinacy*, apart: for R_c-shaped and determinate `f` and `g`, every copairing is
   determinate;
5. *so it is a representative* (`CopairingsAt S`), with a closed value of each sort; and *witness
   independence* (`CopairCongrAt S`), with a sort oracle besides. -/
def copairings : Prop :=
  ∀ S : SortSignature,
    (∀ f g : RawConstellation signature, ∃ F, CopairOf (rootSite 0) f g F) ∧
    (∀ (A B C : CaseSort S.Base) (f g F : RawConstellation signature),
      PerStarArrow (arrowQuotientTyping B A) 0 1 f → PerStarArrow (arrowQuotientTyping C A) 0 1 g →
      CopairOf (rootSite 0) f g F →
        PerStarArrow (arrowQuotientTyping (.sum B C) A) 0 1 F ∧
        ∀ x y, arrowQuotientRel (.sum B C) A F x y ↔
          (∃ u, x = inlTerm u ∧ arrowQuotientRel B A f u y) ∨
            (∃ u, x = inrTerm u ∧ arrowQuotientRel C A g u y)) ∧
    (∀ d : CaseSort S.Base → Term signature, (∀ s, IsValue S s (d s)) →
      ∀ (A B C : CaseSort S.Base) (f g F : RawConstellation signature),
        RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f →
        arrowSequent (arrowQuotientTyping B A) 0 1 f →
        RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g →
        arrowSequent (arrowQuotientTyping C A) 0 1 g → CopairOf (rootSite 0) f g F →
          RcShaped (arrowQuotientTyping (.sum B C) A) (arrowPlacement 0 1) F ∧
            arrowSequent (arrowQuotientTyping (.sum B C) A) 0 1 F) ∧
    (∀ (A B C : CaseSort S.Base) (f g F : RawConstellation signature),
      RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f →
      RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g →
      Determinate (arrowLocation (arrowQuotientTyping B A) 0 1) (arrowPlacement 0 1) f →
      Determinate (arrowLocation (arrowQuotientTyping C A) 0 1) (arrowPlacement 0 1) g →
      CopairOf (rootSite 0) f g F →
        Determinate (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) (arrowPlacement 0 1) F) ∧
    ∀ d : CaseSort S.Base → Term signature, (∀ s, IsValue S s (d s)) →
      CopairingsAt S ∧ (SortOracle S → CopairCongrAt S)

/-- **The statement: β and η of the copairing, through actual cuts** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `copairLaws_holds`; ledger G1.comp, given S0.*, S1.syntax
and S1.wire; TFb record 7230026267 §2, l. 64, "[f, g]∘inl ~ps f", l. 65; IK report l. 334, "β by
execution"), over every sort signature with a sort oracle and a closed value of each sort, given
Lemma A at the fixed typing:
1. *β on representatives*: for representatives `f : B → A` and `g : C → A`, every copairing `F`,
   and every execution `E` of the wired cut of `ι₁` (resp. `ι₂`) against `F`, `E ≃_c f` (resp.
   `g`);
2. *η on representatives*: for a representative `h : B + C → A`, every execution `E₁` of `ι₁`
   against `h`, every `E₂` of `ι₂` against `h`, and every copairing `F` of the two, `F ≃_c h`;
3. *on the classes*, through the owner's composition, at every proof of the statements that it
   reads: `[p, q] ∘ ι₁ = p`, `[p, q] ∘ ι₂ = q` and `[h ∘ ι₁, h ∘ ι₂] = h`, equalities of classes.

No `HMGU`: the executions of 1 and 2 are supplied, and the existence of the composites in 3 is the
hypothesis `arrowQuotientExecutionsAt S`, which `HMGU` gives. -/
def copairLaws : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (hj : InjectionsAt S) (hA : arrowQuotientLemmaAAt S),
    (∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep B A) (g : ArrowQuotientRep C A)
        (F E : RawConstellation signature), CopairOf (rootSite 0) f.1 g.1 F →
      (CompositeExecution 1 (injArrow false) F E →
          EquivC (arrowLocation (arrowQuotientTyping B A) 0 1) E f.1) ∧
        (CompositeExecution 1 (injArrow true) F E →
          EquivC (arrowLocation (arrowQuotientTyping C A) 0 1) E g.1)) ∧
    (∀ (A B C : CaseSort S.Base) (h : ArrowQuotientRep (.sum B C) A)
        (E₁ E₂ F : RawConstellation signature),
      CompositeExecution 1 (injArrow false) h.1 E₁ → CompositeExecution 1 (injArrow true) h.1 E₂ →
      CopairOf (rootSite 0) E₁ E₂ F →
        EquivC (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) F h.1) ∧
    ∀ (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hex : arrowQuotientExecutionsAt S)
      (hc : arrowQuotientCongrAt S),
      (∀ (A B C : CaseSort S.Base) (p : ArrowQuotientHom B A) (q : ArrowQuotientHom C A),
        ArrowQuotientHom.comp hex hA hc (inl hj B C) (copair hk hkc p q) = p ∧
          ArrowQuotientHom.comp hex hA hc (inr hj B C) (copair hk hkc p q) = q) ∧
      ∀ (A B C : CaseSort S.Base) (h : ArrowQuotientHom (.sum B C) A),
        copair hk hkc (ArrowQuotientHom.comp hex hA hc (inl hj B C) h)
          (ArrowQuotientHom.comp hex hA hc (inr hj B C) h) = h

/-- **The statement: `B + C` is a coproduct in the owner's category, relative to every object**
(target, proved in `CaseTyped.ArrowQuotientUniversalProofs`: `coproducts_holds`; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 57; IK report l. 331, "A + B is a
coproduct, with [f, g]"), over every sort signature with a sort oracle and a closed value of each
sort, at every proof of the hypotheses of `arrowQuotientCategoryOf`:
`LocalisedStellar.CategoryData`'s `IsCoprod` of the injections' classes, with every sort of `S` a
test object. The mediating class is the copairing. No `HMGU` is an argument. -/
def coproducts : Prop :=
  ∀ (S : SortSignature), SortOracle S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (hj : InjectionsAt S) (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc) (B C : CaseSort S.Base),
      (arrowQuotientCategoryOf hι hex hA hc hl).IsCoprod (fun _ => True) (inl hj B C) (inr hj B C)

/-! ## The targets: binary products -/

/-- **The statement: the projections, their parts apart** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `projections_holds`; ledger G1.comp, given S0.* and
S1.syntax; TFb record 7230026267 §2, l. 59), over every sort signature with a closed value of each
sort, at every two sorts `B` and `C`:
1. *typing and membership*: `π₁` is R_c-shaped at `⊢ (B × C)^⊥, B` and a member of it, and `π₂`
   at `⊢ (B × C)^⊥, C`;
2. *determinacy*, apart: both are literally determinate;
3. *so they are representatives* (`ProjectionsAt S`);
4. *their relations*: `π₁` relates `pair(b, c)` to `b` and `π₂` to `c`, for closed values `b` of
   `B` and `c` of `C`, and nothing else: equalities of relations. -/
def projections : Prop :=
  ∀ (S : SortSignature) (d : CaseSort S.Base → Term signature), (∀ s, IsValue S s (d s)) →
    (∀ B C : CaseSort S.Base,
      (RcShaped (arrowQuotientTyping (.prod B C) B) (arrowPlacement 0 1) (projArrow false) ∧
        arrowSequent (arrowQuotientTyping (.prod B C) B) 0 1 (projArrow false)) ∧
      (RcShaped (arrowQuotientTyping (.prod B C) C) (arrowPlacement 0 1) (projArrow true) ∧
        arrowSequent (arrowQuotientTyping (.prod B C) C) 0 1 (projArrow true))) ∧
    (∀ B C : CaseSort S.Base,
      Determinate (arrowLocation (arrowQuotientTyping (.prod B C) B) 0 1) (arrowPlacement 0 1)
          (projArrow false) ∧
        Determinate (arrowLocation (arrowQuotientTyping (.prod B C) C) 0 1) (arrowPlacement 0 1)
          (projArrow true)) ∧
    ProjectionsAt S ∧
    ∀ (B C : CaseSort S.Base) (x y : Term signature),
      (arrowQuotientRel (.prod B C) B (projArrow false) x y ↔
        ∃ b c, x = pairTerm b c ∧ IsValue S B b ∧ IsValue S C c ∧ y = b) ∧
      (arrowQuotientRel (.prod B C) C (projArrow true) x y ↔
        ∃ b c, x = pairTerm b c ∧ IsValue S B b ∧ IsValue S C c ∧ y = c)

/-- **The statement: the pairing by execution, its parts apart** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `pairings_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU; TFb's R7; IK report l. 330), over every sort signature:
1. *existence, for every representative*: with principal unifiers (`HMGU`), a sort oracle, a code
   of the sorts and a closed value of each sort, `PairingsAt S`;
2. *existence on the classes, from it*: `PairingsAt S` gives `PairingClassesAt S`, with no
   hypothesis; the converse is not stated;
3. *typing, membership and relation*, with a sort oracle, a code and values: for R_c-shaped
   members `f : A → B` and `g : A → C`, every pairing execution is R_c-shaped and a member of
   `⊢ A^⊥, B × C`, relating `x` to `pair(e₁, e₂)` exactly when `f` relates `x` to `e₁` and `g`
   relates `x` to `e₂`; determinacy is neither asked nor given;
4. *determinacy*, apart: for case-defined `f` and `g`, every pairing execution is determinate;
5. *so it is a representative* (`PairingClosureAt S`), and *witness independence*: every pairing
   execution of `≃_c` representatives is `≃_c` to every other.

`HMGU` is a hypothesis of clause 1 only; clauses 3 to 5 are about supplied executions. -/
def pairings : Prop :=
  ∀ S : SortSignature,
    (HMGU → SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) → PairingsAt S) ∧
    (PairingsAt S → PairingClassesAt S) ∧
    (SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) →
      (∀ (A B C : CaseSort S.Base) (f g P : RawConstellation signature),
        RcShaped (arrowQuotientTyping A B) (arrowPlacement 0 1) f →
        arrowSequent (arrowQuotientTyping A B) 0 1 f →
        RcShaped (arrowQuotientTyping A C) (arrowPlacement 0 1) g →
        arrowSequent (arrowQuotientTyping A C) 0 1 g → PairingExecution 0 f g P →
          RcShaped (arrowQuotientTyping A (.prod B C)) (arrowPlacement 0 1) P ∧
          arrowSequent (arrowQuotientTyping A (.prod B C)) 0 1 P ∧
          ∀ x y, arrowQuotientRel A (.prod B C) P x y ↔
            ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧ arrowQuotientRel A B f x e₁ ∧
              arrowQuotientRel A C g x e₂) ∧
      (∀ (A B C : CaseSort S.Base) (f g P : RawConstellation signature),
        CaseArrow (arrowQuotientTyping A B) 0 1 f → CaseArrow (arrowQuotientTyping A C) 0 1 g →
        PairingExecution 0 f g P →
          Determinate (arrowLocation (arrowQuotientTyping A (.prod B C)) 0 1)
            (arrowPlacement 0 1) P) ∧
      PairingClosureAt S ∧
      ∀ (A B C : CaseSort S.Base) (f f' : ArrowQuotientRep A B) (g g' : ArrowQuotientRep A C),
        EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 f'.1 →
        EquivC (arrowLocation (arrowQuotientTyping A C) 0 1) g.1 g'.1 →
        ∀ P P', PairingExecution 0 f.1 g.1 P → PairingExecution 0 f'.1 g'.1 P' →
          EquivC (arrowLocation (arrowQuotientTyping A (.prod B C)) 0 1) P P')

/-- **The statement: TFb's joint refinement `⟨f, g⟩`, against the pairing by execution** (target,
proved in `CaseTyped.ArrowQuotientUniversalProofs`: `jointRefinements_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; TFb's R7, TFb report l. 168; IK report l. 330, "A × B is a
product, with π_i and ⟨f, g⟩ the joint refinement"; the pairing that `Naturals.productsNat` names),
over every sort signature:
1. *existence*, with principal unifiers (`HMGU`), for every representative `f : A → B` and every
   representative `g : A → C`: a joint refinement of `f` and `g` at the arrows' placement
   (`IsJointRefinement`, from `(0, [])` to `(1, [])`);
2. *closure*, with a sort oracle, a code and values: every joint refinement of representatives is
   a case-defined arrow `A → B × C`, with the relation of the pairing, and is `≃_c` to every
   pairing execution of `f` and `g`. -/
def jointRefinements : Prop :=
  ∀ S : SortSignature,
    (HMGU → ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C),
      ∃ h, IsJointRefinement (rootSite 0) (rootSite 1) (rootSite 1) (rootSite 1) f.1 g.1 h) ∧
    (SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
      (∀ s, IsValue S s (d s)) →
      ∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C)
        (h : RawConstellation signature),
        IsJointRefinement (rootSite 0) (rootSite 1) (rootSite 1) (rootSite 1) f.1 g.1 h →
          CaseArrow (arrowQuotientTyping A (.prod B C)) 0 1 h ∧
          (∀ x y, arrowQuotientRel A (.prod B C) h x y ↔
            ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧ arrowQuotientRel A B f.1 x e₁ ∧
              arrowQuotientRel A C g.1 x e₂) ∧
          ∀ P, PairingExecution 0 f.1 g.1 P →
            EquivC (arrowLocation (arrowQuotientTyping A (.prod B C)) 0 1) h P)

/-- **The statement: β and η of the pairing, through actual cuts** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `pairLaws_holds`; ledger G1.comp, given S0.*, S1.syntax
and S1.wire; TFb record 7230026267 §2, l. 63, "β by execution: π_i∘⟨f₁, f₂⟩ ≃_c f_i", l. 65; IK
report l. 334), over every sort signature with a sort oracle, a code of its sorts and a closed value
of each sort, given Lemma A at the fixed typing:
1. *β on representatives*: for representatives `f : A → B` and `g : A → C`, every pairing execution
   `P`, and every execution `E` of the wired cut of `P` against `π₁` (resp. `π₂`), `E ≃_c f` (resp.
   `g`);
2. *η on representatives*: for a representative `h : A → B × C`, every execution `E₁` of `h`
   against `π₁`, every `E₂` of `h` against `π₂`, and every pairing execution `P` of the two,
   `P ≃_c h`;
3. *on the classes*, through the owner's composition and the chosen pairing, at every proof of the
   statements that they read: `π₁ ∘ ⟨p, q⟩ = p`, `π₂ ∘ ⟨p, q⟩ = q` and `⟨π₁ ∘ h, π₂ ∘ h⟩ = h`,
   equalities of classes.

No `HMGU`: the executions of 1 and 2 are supplied, and the existence of the composites and of the
pairings in 3 are the hypotheses `arrowQuotientExecutionsAt S` and `PairingClassesAt S`, which
`HMGU` gives. -/
def pairLaws : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (hπ : ProjectionsAt S) (hA : arrowQuotientLemmaAAt S),
    (∀ (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B) (g : ArrowQuotientRep A C)
        (P E : RawConstellation signature), PairingExecution 0 f.1 g.1 P →
      (CompositeExecution 1 P (projArrow false) E →
          EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) E f.1) ∧
        (CompositeExecution 1 P (projArrow true) E →
          EquivC (arrowLocation (arrowQuotientTyping A C) 0 1) E g.1)) ∧
    (∀ (A B C : CaseSort S.Base) (h : ArrowQuotientRep A (.prod B C))
        (E₁ E₂ P : RawConstellation signature),
      CompositeExecution 1 h.1 (projArrow false) E₁ → CompositeExecution 1 h.1 (projArrow true) E₂ →
      PairingExecution 0 E₁ E₂ P →
        EquivC (arrowLocation (arrowQuotientTyping A (.prod B C)) 0 1) P h.1) ∧
    ∀ (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S)
      (hc : arrowQuotientCongrAt S),
      (∀ (A B C : CaseSort S.Base) (p : ArrowQuotientHom A B) (q : ArrowQuotientHom A C),
        ArrowQuotientHom.comp hex hA hc (pair hpc hpk p q) (fst hπ B C) = p ∧
          ArrowQuotientHom.comp hex hA hc (pair hpc hpk p q) (snd hπ B C) = q) ∧
      ∀ (A B C : CaseSort S.Base) (h : ArrowQuotientHom A (.prod B C)),
        pair hpc hpk (ArrowQuotientHom.comp hex hA hc h (fst hπ B C))
          (ArrowQuotientHom.comp hex hA hc h (snd hπ B C)) = h

/-- **The statement: `B × C` is a product in the owner's category, relative to every object**
(target, proved in `CaseTyped.ArrowQuotientUniversalProofs`: `products_holds`; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 57; IK report l. 330), over every sort
signature with a sort oracle, a code of its sorts and a closed value of each sort, with pairings on
the classes (`PairingClassesAt S`), at every proof of the hypotheses of `arrowQuotientCategoryOf`:
`LocalisedStellar.CategoryData`'s `IsProd` of the projections' classes, with every sort of `S` a
test object. The mediating class is the chosen pairing. `HMGU` is not an argument: the existence of
pairings on the classes and of composites are. -/
def products : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (hπ : ProjectionsAt S), PairingClassesAt S →
    ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc) (B C : CaseSort S.Base),
      (arrowQuotientCategoryOf hι hex hA hc hl).IsProd (fun _ => True) (fst hπ B C) (snd hπ B C)

/-! ## The targets: with principal unifiers, by the embedding, at the generated types -/

/-- **The statement: with principal unifiers, the owner's category has a terminal object, binary
coproducts and binary products, relative to every object** (target, proved in
`CaseTyped.ArrowQuotientUniversalProofs`: `category_holds`; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU), over every sort signature with a sort oracle, a code of its sorts and a closed
value of each sort: `arrowQuotientCategory O K hd hMGU` has `1` terminal, `B + C` with the
injections a coproduct, and `B × C` with the projections a product. `HMGU` gives the existence of
composites and of pairings, and is used for nothing else. -/
def category : Prop :=
  ∀ (S : SortSignature) (O : SortOracle S) (K : SortCode S) (d : CaseSort S.Base → Term signature)
    (hd : ∀ s, IsValue S s (d s)) (hMGU : HMGU),
    (arrowQuotientCategory O K hd hMGU).IsTerminal (fun _ => True) .one ∧
    (∀ (hj : InjectionsAt S) (B C : CaseSort S.Base),
      (arrowQuotientCategory O K hd hMGU).IsCoprod (fun _ => True) (inl hj B C) (inr hj B C)) ∧
    ∀ (hπ : ProjectionsAt S) (B C : CaseSort S.Base),
      (arrowQuotientCategory O K hd hMGU).IsProd (fun _ => True) (fst hπ B C) (snd hπ B C)

/-- **The statement: the embedding of the generated types preserves the terminal object, binary
coproducts and binary products, against every object of the target category** (target, proved in
`CaseTyped.ArrowQuotientUniversalInstances`: `preservation_holds`; ledger G3.PM, given S0.*,
S1.syntax and S1.wire; the review of #551, 6175459804, item 6: "Prove the embedding preserves the
universal structures against arbitrary target objects, not merely via full faithfulness"; the review
of #542, 6171532939, item 6; IK report l. 445), over every sort signature with a sort oracle, a code
of its sorts and a closed value of each sort, at every proof of the two statements that the
embedding's map reads:
1. *the constructions go to the constructions*: the map on classes (`arrowQuotientLift`) sends
   `toUnit`, `inl`, `inr`, `fst` and `snd` at the generated types to the same at the lifted sorts,
   copairing to copairing and pairing to pairing, at every proof of what they read: equalities of
   classes;
2. *universality against every object*: in the owner's category at `S`, at every proof of its
   hypotheses and with pairings on the classes, the lift of `1` is terminal, the images of the
   injections are a coproduct and the images of the projections a product, each relative to every
   sort of `S` (`fun _ => True`), the sorts outside the image included.

Clause 2 is proved in the category at `S`, from its own constructions, not from the embedding's
full faithfulness, which gives bijections of hom-sets between lifted sorts only. -/
def preservation : Prop :=
  ∀ (S : SortSignature), SortOracle S → SortCode S → ∀ d : CaseSort S.Base → Term signature,
    (∀ s, IsValue S s (d s)) →
    ∀ (ha : arrowQuotientLiftArrowsAt S) (he : arrowQuotientLiftEquivCAt S),
    (∀ (hT₀ : ToUnitAt genSignature) (hT : ToUnitAt S) (A : CaseSort genSignature.Base),
      arrowQuotientLift ha he (toUnit hT₀ A) = toUnit hT (liftGenSort S A)) ∧
    (∀ (hj₀ : InjectionsAt genSignature) (hj : InjectionsAt S) (B C : CaseSort genSignature.Base),
      arrowQuotientLift ha he (inl hj₀ B C) = inl hj (liftGenSort S B) (liftGenSort S C) ∧
        arrowQuotientLift ha he (inr hj₀ B C) = inr hj (liftGenSort S B) (liftGenSort S C)) ∧
    (∀ (hπ₀ : ProjectionsAt genSignature) (hπ : ProjectionsAt S)
        (B C : CaseSort genSignature.Base),
      arrowQuotientLift ha he (fst hπ₀ B C) = fst hπ (liftGenSort S B) (liftGenSort S C) ∧
        arrowQuotientLift ha he (snd hπ₀ B C) = snd hπ (liftGenSort S B) (liftGenSort S C)) ∧
    (∀ (hk₀ : CopairingsAt genSignature) (hkc₀ : CopairCongrAt genSignature)
        (hk : CopairingsAt S) (hkc : CopairCongrAt S) (A B C : CaseSort genSignature.Base)
        (p : ArrowQuotientHom B A) (q : ArrowQuotientHom C A),
      arrowQuotientLift ha he (copair hk₀ hkc₀ p q) =
        copair hk hkc (arrowQuotientLift ha he p) (arrowQuotientLift ha he q)) ∧
    (∀ (hpc₀ : PairingClassesAt genSignature) (hpk₀ : PairingClosureAt genSignature)
        (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (A B C : CaseSort genSignature.Base)
        (p : ArrowQuotientHom A B) (q : ArrowQuotientHom A C),
      arrowQuotientLift ha he (pair hpc₀ hpk₀ p q) =
        pair hpc hpk (arrowQuotientLift ha he p) (arrowQuotientLift ha he q)) ∧
    ∀ (hj₀ : InjectionsAt genSignature) (hπ₀ : ProjectionsAt genSignature), PairingClassesAt S →
    ∀ (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
      (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
      (hl : arrowQuotientClassLawsAt hι hex hA hc),
      (arrowQuotientCategoryOf hι hex hA hc hl).IsTerminal (fun _ => True) (liftGenSort S .one) ∧
      (∀ B C : CaseSort genSignature.Base,
        (arrowQuotientCategoryOf hι hex hA hc hl).IsCoprod (fun _ => True)
          (arrowQuotientLift ha he (inl hj₀ B C)) (arrowQuotientLift ha he (inr hj₀ B C))) ∧
      ∀ B C : CaseSort genSignature.Base,
        (arrowQuotientCategoryOf hι hex hA hc hl).IsProd (fun _ => True)
          (arrowQuotientLift ha he (fst hπ₀ B C)) (arrowQuotientLift ha he (snd hπ₀ B C))

/-- **The statement: at the generated types, the owner's constructions are `CaseHom`'s** (target,
proved in `CaseTyped.ArrowQuotientUniversalInstances`: `generated_holds`; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU; the review of #548, 6173764333, item 6), at every proof of what
they read: `toUnit`, `inl`, `inr`, `copair`, `fst` and `snd` at `genSignature` are `CaseHom.toUnit`,
`CaseHom.inl`, `CaseHom.inr`, `CaseHom.copair`, `CaseHom.fst` and `CaseHom.snd`, and `pair` is
`CaseHom.pair hMGU`, for every proof of `HMGU`: equalities of classes, in `CaseHom`, the owner's
hom-type there. `CaseHom`'s constructions and theorems are unchanged. -/
def generated : Prop :=
  (∀ (hT : ToUnitAt genSignature) (A : CaseSort genSignature.Base),
    toUnit hT A = CaseHom.toUnit A) ∧
  (∀ (hj : InjectionsAt genSignature) (B C : CaseSort genSignature.Base),
    inl hj B C = CaseHom.inl B C ∧ inr hj B C = CaseHom.inr B C) ∧
  (∀ (hk : CopairingsAt genSignature) (hkc : CopairCongrAt genSignature)
      (A B C : CaseSort genSignature.Base) (p : CaseHom B A) (q : CaseHom C A),
    copair hk hkc p q = CaseHom.copair p q) ∧
  (∀ (hπ : ProjectionsAt genSignature) (B C : CaseSort genSignature.Base),
    fst hπ B C = CaseHom.fst B C ∧ snd hπ B C = CaseHom.snd B C) ∧
  ∀ (hMGU : HMGU) (hpc : PairingClassesAt genSignature) (hpk : PairingClosureAt genSignature)
    (A B C : CaseSort genSignature.Base) (p : CaseHom A B) (q : CaseHom A C),
    pair hpc hpk p q = CaseHom.pair hMGU p q

end ArrowQuotientUniversal

end TranscendentalSyntax.MLL.CaseTyped
