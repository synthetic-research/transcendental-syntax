import Experiments.CaseTyped.Empty.Regime
import Experiments.CaseTyped.ArrowQuotient

/-!
# R_c⁰: the category M⁰ of RA members up to `≃_c`, composed under Ex⁰, as data from statements

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module defines, statement first, ET's category M⁰ of the
extension E-0 (P2 of the R_c⁺ Lean plan, issuecomment-7284732686, l. 134): its hom-types, the
statements that its identities and its composition read, and the category built from them,
**with no proof but those a definition needs**. Whether the statements hold is the target
`Empty.zeroCategory` (`CaseTyped.Empty.Targets`).

**What it defines.**
- *The arrows of M⁰* (`ZeroArrow`): at the fixed typing `arrowQuotientTyping A B`, the members of
  `⊢ A^⊥, B` that are RA (`RelaxedAdmissible`, S2). ET: "M⁰(A, B) := RA members / ≃_c".
- *The hom-types* (`ZeroRep`, `zeroSetoid`, `ZeroHom`, `ZeroHom.ofRep`): the representatives, `≃_c`
  at the location of `⊢ A^⊥, B` as a setoid on them, and its quotient, as `CaseTyped.ArrowQuotient`
  builds the base's `ArrowQuotientHom` from the case-defined arrows.
- *The identity* (`zeroId`): `[+i(x), −o(x)]` at an inhabited type, and `∅` at an uninhabited one
  (ET: "id_0 = ∅"; at an uninhabited type the identity star is untyped, Z2 keeping `x` off it).
- *Composition under Ex⁰*: the composites of M⁰ are H3c's selected composites
  (`SelectedCompositeExecution`, `CaseTyped.CutDischarge`), the wired cut of `f`, relocated, against
  `g`, relocated, executed under ES2022's `D`, discarding every diagram with a free ray at a cut
  site. At M⁰'s cuts every cut site is case-typed, so this is Ex⁰ (S3; the target
  `Empty.concealedIsSelected`).
- *The six statements that the construction reads*, at the fixed typing: the identity is an arrow
  of M⁰ (`zeroIdentityAt`); composites exist (`zeroExecutionsAt`, which `HMGU` is to give); every
  composite is an arrow of M⁰ with the composite relation (`zeroLemmaAAt`); `≃_c` is a congruence
  (`zeroCongrAt`); the identity is a unit (`zeroUnitsAt`); composition is associative
  (`zeroAssocAt`). They are the base's `arrowQuotientIdentityAt` to `arrowQuotientAssocAt`, with RA
  members for case-defined arrows, `zeroId` for the identity star and Ex⁰ for the freezing
  execution.
- *The operations and the category* (`ZeroRep.id`, `ZeroRep.comp`, `ZeroHom.id`, `ZeroHom.comp`,
  `zeroClassLawsAt`, `zeroCategoryOf`): as the base's quotient owner builds them, a composite chosen
  from the existence statement, and the category from the classes' unit and associativity
  equations, as `LocalisedStellar.CategoryData`.

**Source contract.** ET's record (issuecomment-7237443079), §2, E6, l. 35: "The hom-sets
M⁰(A, B) := RA members / ≃_c"; l. 34: "id_0 = ∅ is a two-sided identity on the nose under Ex⁰";
E8, l. 56: "M⁰ is a category, with 0 strict initial". ET's report (evidence/judgment-P1/ET), §1.2,
R1 (d), l. 120, and (e), ll. 130–133; §1.4, R6 (c), ll. 207–214: "RA members are closed under Ex⁰:
by T3 for non-empty arrows [verified: VH], and by (b) for ∅. Associativity and the unit laws hold on
the nose, and composition is well defined on ≃_c-classes". VET's report, §1.2 (d), ll. 161–169,
which confirms it relative to T3 and VH's congruence. The construction follows the base's quotient
owner, `CaseTyped.ArrowQuotient` (the review of #531, 6165264900, items 7 and 8), letter for letter
where the content is the same.

**What is not claimed.** That M⁰ is a category, that `0` is a strict initial object, or that M⁰ is
equivalent to the finite sets: targets (`Empty.zeroCategory`, `Empty.zeroStrictInitial`), or, for
`M⁰ ≃ FinSet`, the plan's later item 6 (l. 664), not stated here. That composites exist without
principal unifiers: `zeroExecutionsAt` is a hypothesis of composition, as in the base. No resolution
of the closure principle at `0`: M⁰ composes under Ex⁰, the composition of the extension's own
definitions; Resolution A would compose under GC's `Ex_sl` with freezing, a different composition,
not defined here.

**Choices made here, where the sources leave them open.**
- *The fixed typing* is the base's `arrowQuotientTyping` at `emptyBaseSignature`, the atom `0` of
  sort `A` and the atom `1` of sort `B`, as for the base's quotient owner.
- *The identity is chosen by the syntax* of its type (`inhabited`), not by a statement: the two
  cases are ET's, `[+i(x), −o(x)]` and `∅`.
- *M⁰ composes by H3c's selected execution*, the base's own definition of discharge at the cut
  sites, rather than by a second definition with the same content: at M⁰'s cuts all cut sites are
  case-typed.
- *The cut is at the atom `1`*, `B`'s in the typing of `f : A → B`, as `arrowQuotientExecutionsAt`
  cuts.

**Choice.** No `Classical.choice`: `ZeroArrow`, `ZeroRep`, `zeroSetoid`, `ZeroHom`,
`ZeroHom.ofRep`, `zeroId`, `zeroIdentityAt`, `ZeroRep.id` and `ZeroHom.id`. The statements
`zeroExecutionsAt` to `zeroAssocAt` mention `SelectedCompositeExecution`, which uses it through
`SiteRelocation.relocate` and `LinkDiagram.outputStar`, as the base's composition statements do;
`ZeroRep.comp` chooses a composite by `Classical.choose`, and `ZeroHom.comp`, `zeroClassLawsAt` and
`zeroCategoryOf` inherit it.

**Ledger** (plan §4). Scope: empty. Support (lean target, as a specification's definitions are):
`ZeroArrow`, `ZeroRep`, `zeroSetoid`, `ZeroHom`, `ZeroHom.ofRep`, `zeroId`, `zeroIdentityAt`,
`ZeroRep.id` and `ZeroHom.id` (G2.notest, given S0.*, S2.zero and S2.RA: the hom-sets of E6);
`zeroLemmaAAt`, `zeroCongrAt`, `zeroUnitsAt` and `zeroAssocAt` (G2.absorb, given S0.*, S1.wire,
S2.zero, S2.RA and S2.Ex0: M⁰ is a category under Ex⁰, E8 (c)); `zeroExecutionsAt`,
`ZeroRep.comp`, `ZeroHom.comp`, `zeroClassLawsAt` and `zeroCategoryOf` (G2.absorb, with L.hMGU
besides, for the existence of composites that they read). Supplied here: nothing. Generated here:
nothing.

**Imports.** `CaseTyped.Empty.Regime`, and through it `CaseTyped.CutDischarge`
(`SelectedCompositeExecution`); `CaseTyped.ArrowQuotient` (`arrowQuotientTyping`,
`arrowQuotientRel`, `LocalisedStellar.CategoryData`), and through it `CaseTyped.Behaviours`
(`EquivC`, `arrowSequent`, `arrowLocation`, `arrowPlacement`) and `CaseTyped.Targets`
(`Fixtures.idArrow`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The hom-types -/

/-- **An arrow `A → B` of M⁰, as a representative** (support; ledger G2.notest; ET record l. 35,
"M⁰(A, B) := RA members / ≃_c"; ET report §1.2, R1 (d), l. 120): at the fixed typing
`arrowQuotientTyping A B`, an RA constellation (`RelaxedAdmissible`, S2) that is a member of
`⊢ A^⊥, B`. No choice. -/
def ZeroArrow (A B : ZeroSort) (f : RawConstellation signature) : Prop :=
  RelaxedAdmissible (arrowQuotientTyping A B) (arrowPlacement 0 1) f ∧
    arrowSequent (arrowQuotientTyping A B) 0 1 f

/-- **The representatives of the arrows `A → B` of M⁰** (support; ledger G2.notest), as the base's
`ArrowQuotientRep`. No choice. -/
abbrev ZeroRep (A B : ZeroSort) : Type :=
  {f : RawConstellation signature // ZeroArrow A B f}

/-- **`≃_c` on the representatives** (support; ledger G2.notest): `EquivC` at the location of
`⊢ A^⊥, B`, an equivalence relation, as the base's `arrowQuotientSetoid`. No choice. -/
def zeroSetoid (A B : ZeroSort) : Setoid (ZeroRep A B) where
  r f g := EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 g.1
  iseqv := ⟨fun _ _ _ => Iff.rfl, EquivC.symm, EquivC.trans⟩

/-- **The hom-type `M⁰(A, B)`** (support; ledger G2.notest; ET record l. 35): the `≃_c`-classes of
the RA members of `⊢ A^⊥, B`. No choice. -/
def ZeroHom (A B : ZeroSort) : Type :=
  Quotient (zeroSetoid A B)

/-- **The class of a representative** (support; ledger G2.notest). No choice. -/
def ZeroHom.ofRep {A B : ZeroSort} (f : ZeroRep A B) : ZeroHom A B :=
  Quotient.mk (zeroSetoid A B) f

/-- **The identity of M⁰ at `A`** (support; ledger G2.notest; ET record l. 34, "id_0 = ∅"; ET report
§1.2, R1 (e), l. 130): `[+i(x), −o(x)]` (`Fixtures.idArrow`) at an inhabited type, and the empty
constellation at an uninhabited one, where Z2 leaves the identity star untyped. No choice. -/
def zeroId (A : ZeroSort) : RawConstellation signature :=
  if inhabited A then Fixtures.idArrow else emptyConstellation signature

/-! ## The statements that M⁰ reads

Each is a statement at the fixed typing, the base's statement of the same name with `Arrow` for
`Zero` (`CaseTyped.ArrowQuotient`), read for the RA members, `zeroId` and Ex⁰. None is assumed
here: the target `Empty.zeroCategory` says that they hold. -/

/-- **The identity is an arrow of M⁰ at every type** (support, a statement's shape; ledger
G2.notest): `zeroId A` is an RA member of `⊢ A^⊥, A`. The identity class reads it. No choice. -/
def zeroIdentityAt : Prop :=
  ∀ A : ZeroSort, ZeroArrow A A (zeroId A)

/-- **Composites exist under Ex⁰** (support, a statement's shape; ledger G2.absorb, given L.hMGU):
the wired cut of representatives `f : A → B` and `g : B → C` has a selected execution, at some
relocations of a composite. What composition on the classes takes in place of `HMGU`. -/
def zeroExecutionsAt : Prop :=
  ∀ (A B C : ZeroSort) (f : ZeroRep A B) (g : ZeroRep B C),
    ∃ E, SelectedCompositeExecution 1 f.1 g.1 E

/-- **Lemma A under Ex⁰** (support, a statement's shape; ledger G2.absorb; ET report §1.4, R6 (c),
l. 208, "RA members are closed under Ex⁰"): every composite of representatives `f : A → B` and
`g : B → C` is an arrow `A → C` of M⁰, with the composite relation `R_g ∘ R_f`. About supplied
executions: no `HMGU`. -/
def zeroLemmaAAt : Prop :=
  ∀ (A B C : ZeroSort) (f : ZeroRep A B) (g : ZeroRep B C) (E : RawConstellation signature),
    SelectedCompositeExecution 1 f.1 g.1 E →
      ZeroArrow A C E ∧ ∀ x z, arrowQuotientRel A C E x z ↔
        ∃ y, arrowQuotientRel A B f.1 x y ∧ arrowQuotientRel B C g.1 y z

/-- **`≃_c` is a congruence for composition under Ex⁰** (support, a statement's shape; ledger
G2.absorb; ET report l. 209, "composition is well defined on ≃_c-classes"): composites of `≃_c`
representatives are `≃_c`. About supplied executions: no `HMGU`. -/
def zeroCongrAt : Prop :=
  ∀ (A B C : ZeroSort) (f f' : ZeroRep A B) (g g' : ZeroRep B C),
    EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) f.1 f'.1 →
    EquivC (arrowLocation (arrowQuotientTyping B C) 0 1) g.1 g'.1 →
    ∀ E E', SelectedCompositeExecution 1 f.1 g.1 E → SelectedCompositeExecution 1 f'.1 g'.1 E' →
      EquivC (arrowLocation (arrowQuotientTyping A C) 0 1) E E'

/-- **The identity is a unit up to `≃_c` under Ex⁰** (support, a statement's shape; ledger
G2.absorb; ET report l. 209, "the unit laws hold on the nose", of which this is the `≃_c` form):
every composite of `zeroId A` then a representative `f`, and of `f` then `zeroId B`, is `≃_c` to
`f`. About supplied executions: no `HMGU`. -/
def zeroUnitsAt : Prop :=
  ∀ (A B : ZeroSort) (f : ZeroRep A B),
    (∀ E, SelectedCompositeExecution 1 (zeroId A) f.1 E →
      EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) E f.1) ∧
    ∀ E, SelectedCompositeExecution 1 f.1 (zeroId B) E →
      EquivC (arrowLocation (arrowQuotientTyping A B) 0 1) E f.1

/-- **Composition under Ex⁰ is associative up to `≃_c`** (support, a statement's shape; ledger
G2.absorb; ET report l. 209, "Associativity … on the nose", of which this is the `≃_c` form): for
representatives `f`, `g` and `h`, a composite of `(f ; g) ; h` and one of `f ; (g ; h)`, through
any composites of the inner cuts, are `≃_c`. About supplied executions: no `HMGU`. -/
def zeroAssocAt : Prop :=
  ∀ (A B C D : ZeroSort) (f : ZeroRep A B) (g : ZeroRep B C) (h : ZeroRep C D)
    (E₁ E₂ E₃ E₄ : RawConstellation signature),
    SelectedCompositeExecution 1 f.1 g.1 E₁ → SelectedCompositeExecution 1 E₁ h.1 E₂ →
    SelectedCompositeExecution 1 g.1 h.1 E₃ → SelectedCompositeExecution 1 f.1 E₃ E₄ →
      EquivC (arrowLocation (arrowQuotientTyping A D) 0 1) E₂ E₄

/-! ## The operations, and the category -/

/-- **The identity of M⁰ at `A`, as a representative, given that it is one** (support; ledger
G2.notest). No choice. -/
def ZeroRep.id (hι : zeroIdentityAt) (A : ZeroSort) : ZeroRep A A :=
  ⟨zeroId A, hι A⟩

/-- **A composite under Ex⁰, chosen, given that composites exist and Lemma A** (support; ledger
G2.absorb, given L.hMGU): a selected execution of the wired cut of `f` and `g`, chosen by
`Classical.choose`, an arrow of M⁰ by `zeroLemmaAAt`, as the base's `ArrowQuotientRep.comp`. -/
noncomputable def ZeroRep.comp (hex : zeroExecutionsAt) (hA : zeroLemmaAAt) {A B C : ZeroSort}
    (f : ZeroRep A B) (g : ZeroRep B C) : ZeroRep A C :=
  ⟨Classical.choose (hex A B C f g), (hA A B C f g _ (Classical.choose_spec (hex A B C f g))).1⟩

/-- **The identity class of M⁰ at `A`** (support; ledger G2.notest). No choice. -/
def ZeroHom.id (hι : zeroIdentityAt) (A : ZeroSort) : ZeroHom A A :=
  ZeroHom.ofRep (ZeroRep.id hι A)

/-- **Composition on the classes of M⁰, by Ex⁰** (support; ledger G2.absorb, given L.hMGU): the
class of the chosen composite of two representatives, the same for all representatives by
`zeroCongrAt`. `f` comes first: this is `g ∘ f`, as the base's `ArrowQuotientHom.comp`. -/
noncomputable def ZeroHom.comp (hex : zeroExecutionsAt) (hA : zeroLemmaAAt) (hc : zeroCongrAt)
    {A B C : ZeroSort} : ZeroHom A B → ZeroHom B C → ZeroHom A C :=
  Quotient.lift₂ (fun f g => ZeroHom.ofRep (ZeroRep.comp hex hA f g)) fun f g f' g' hf hg =>
    Quotient.sound (hc A B C f f' g g' hf hg _ _ (Classical.choose_spec (hex A B C f g))
      (Classical.choose_spec (hex A B C f' g')))

/-- **The unit and associativity equations of the classes of M⁰** (support, a statement's shape;
ledger G2.absorb, given L.hMGU): as the base's `arrowQuotientClassLawsAt`. -/
def zeroClassLawsAt (hι : zeroIdentityAt) (hex : zeroExecutionsAt) (hA : zeroLemmaAAt)
    (hc : zeroCongrAt) : Prop :=
  (∀ (A B : ZeroSort) (p : ZeroHom A B),
    ZeroHom.comp hex hA hc (ZeroHom.id hι A) p = p ∧
      ZeroHom.comp hex hA hc p (ZeroHom.id hι B) = p) ∧
  ∀ (A B C D : ZeroSort) (p : ZeroHom A B) (q : ZeroHom B C) (r : ZeroHom C D),
    ZeroHom.comp hex hA hc (ZeroHom.comp hex hA hc p q) r =
      ZeroHom.comp hex hA hc p (ZeroHom.comp hex hA hc q r)

/-- **M⁰ as category data, given the classes' laws** (support; ledger G2.absorb, given L.hMGU; ET
record l. 56, "M⁰ is a category"): the types of R_c⁰ as objects, `ZeroHom` as hom-types,
`ZeroHom.id` and `ZeroHom.comp`, read as `LocalisedStellar.CategoryData`, whose `comp g f` is
`g ∘ f`, as the base's `arrowQuotientCategoryOf`. Its hypotheses are the statements that its
identities and its composition read, and the classes' laws. -/
noncomputable def zeroCategoryOf (hι : zeroIdentityAt) (hex : zeroExecutionsAt)
    (hA : zeroLemmaAAt) (hc : zeroCongrAt) (hl : zeroClassLawsAt hι hex hA hc) :
    LocalisedStellar.CategoryData where
  Obj := ZeroSort
  Hom := ZeroHom
  comp g f := ZeroHom.comp hex hA hc f g
  id := ZeroHom.id hι
  id_comp f := (hl.1 _ _ f).2
  comp_id f := (hl.1 _ _ f).1
  assoc h g f := (hl.2 _ _ _ _ f g h).symm

end TranscendentalSyntax.MLL.CaseTyped.Empty
