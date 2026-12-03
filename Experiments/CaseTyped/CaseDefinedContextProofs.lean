import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.ArrowPlacement
import Experiments.CaseTyped.CaseArrowContextProofs
import Experiments.CaseTyped.CaseDefinedContexts
import Experiments.CaseTyped.Composition
import Experiments.CaseTyped.ContextualCongruenceProofs
import Experiments.CaseTyped.CoproductContextProofs
import Experiments.CaseTyped.Coproducts
import Experiments.CaseTyped.CutDischarge
import Experiments.CaseTyped.InternalCompleteness
import Experiments.CaseTyped.PairingContextProofs
import Experiments.CaseTyped.ProductPairing

/-!
# R_c⁺: the contexts whose fixed arrows are case-defined, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the five statements of
`CaseTyped.CaseDefinedContexts`, after the review of #550 (review 6175160045), items 3 and 5.
**All five are proved as stated, and none was found false: the review's conjecture holds.** For a
case-defined arrow, every result of a context of #550's grammar whose fixed arrows are
case-defined is case-defined, `≃_c` is kept for every supplied result, and results exist under
`HMGU`; so on the case-defined arrows the restricted contextual relation is `≃_c`. The fixtures
are proved in `CaseTyped.CaseDefinedContextCalibration`. No statement of
`CaseTyped.CaseDefinedContexts`, #550 or any earlier step is changed here, and every declaration
is in the namespace `CaseDefinedContexts`.

**What it proves.**
- *The six formers on case-defined arrows, at any atoms* (`compositeExecution_of_selected`,
  `selectedComposite_caseArrow`, `selectedComposite_equivC`, `pairingExecution_of_selected`,
  `selectedPairing_caseArrow`, `selectedPairing_equivC`, `copairOf_caseArrow_at`,
  `copairOf_equivC_at`): the library's closure and congruence theorems, read at the atoms of one
  assignment where #550's formers stand. A selected composite or pairing of case-defined arrows is
  an ordinary one, a case-defined arrow having a star (#512's and #527's nonempty
  conservativity); then Lemma A (`compositionLemmaA_holds`), `pairing_caseArrow` and
  `copairOf_caseArrow` give closure for every result, and `compositionCongr_holds`,
  `pairing_congr` and `copairOf_congr` give the congruence. The pairing's and the copairing's
  theorems are at the fixed typing, and are carried to the atoms (`caseArrow_arrowTyping_iff`,
  `arrowLocation_arrowTyping`); the pairing's cut atom is immaterial by definition.
- *Part 1* (`sends_perStarArrow`, `copairContextResultsTyped_holds`): by induction on the context,
  as #550's `CopairContext.exists_sends`, for every result instead of some: the selected
  composites of per-star arrows are per-star arrows (`keyedJoin_of_selected`), so are the
  selected pairings (#537's `selectedPairingsExist_holds`, second clause), and so are the
  copairings at the sum (`CoproductContexts.copairOf_perStarArrow_typing`). No `HMGU`.
- *Part 2* (`sends_caseArrow`, `sends_equivC`, `restrictedClosure_holds`,
  `restrictedEquivC_holds`, `restrictedTotality_holds`, `restrictedContextEquivIsEquivC_holds`):
  (a) and (b) by induction on a restricted context, through the formers above; (c) is #550's
  `CopairContext.exists_sends`, a case-defined arrow being a per-star arrow; and the consequence
  is (b) and the hole, with #498's comparison at the fixed typing (`CaseHom.ofRep_eq_ofRep_iff`,
  `CaseHom.toFun_injective`).

**The route the review asks for.** "Use the existing generated-type quotient/function
correspondence rather than build another category": `≃_c` between case-defined arrows is the
equality of their relations, which are functions of the closed values (D1-b,
`equivC_iff_arrowRel_arrowTyping`; `valueFunction_arrowRel`); each former's result has the
relation that its arguments' give, their composite, pairing or copairing (Lemma A,
`pairing_caseArrow`, `copairOf_caseArrow`); and the congruences used here are proved from these two
facts in the library. No category is built here: the consequence reads #498's `CaseHom.toFun` as
it is.

**Where `HMGU` enters.** In `restrictedTotality_holds` only, through #550's
`CopairContext.exists_sends`, for the existence of each composite and each pairing. Every other
theorem here is about supplied results, and takes none.

**Source contract.** The statements are `CaseTyped.CaseDefinedContexts`', from the review of #550
(review 6175160045), items 3 and 5, and the brief of this step (porter C6, wave 6 of #58's C3
programme), items 1 and 2; its source contract is theirs. The library facts used:
`compositionLemmaA_holds` and `compositionCongr_holds` (`CaseTyped.Composition`, ll. 4501 and
4509); `selectedConservativeNonempty_holds` and `PlainArrowShape.of_perStarArrow`
(`CaseTyped.CutDischarge`, ll. 2841 and 487); `pairing_caseArrow_arrowTyping`,
`pairing_congr_arrowTyping` and `selectedPairingExecution_iff` (`CaseTyped.ProductPairing`,
ll. 1799, 1815 and 2254); `copairOf_caseArrow` and `copairOf_congr` (`CaseTyped.Coproducts`,
ll. 928 and 964); `caseArrow_arrowTyping_iff`, `arrowLocation_arrowTyping`,
`CaseHom.ofRep_eq_ofRep_iff` and `CaseHom.toFun_injective` (`CaseTyped.ArrowCategory`, ll. 431,
425, 833 and 938); `perStarArrow_of_rcShaped` (`CaseTyped.ArrowPlacement`, l. 596);
`exists_occurs_of_rcShaped` (`CaseTyped.InternalCompleteness`, l. 1664); `keyedJoin_of_selected`
(`CaseTyped.ContextualCongruenceProofs`, l. 754); `selectedPairingsExist_holds`
(`CaseTyped.PairingContextProofs`, l. 1231); `CoproductContexts.copairOf_perStarArrow_typing`
(`CaseTyped.CoproductContextProofs`, l. 648); and #550's `CopairContext.exists_sends`
(`CaseTyped.CaseArrowContextProofs`, l. 471).

**What is not claimed.**
- Anything beyond the statements proved: the class of arrows is the case-defined arrows (part 2)
  or the per-star arrows (part 1); the class of contexts is #550's grammar (part 1) or its
  restriction to case-defined fixed arrows (part 2); the relations are `≃_c` and
  `RestrictedContextEquiv`.
- That the restriction is the right class of tests, or B1.5's: B1.5's observations and context
  operation are specified apart from this grammar, which is not all of its external tests.
- A category, a quotient type or an identity type; a universal property in any category; a
  closure of C3 or B1.5; HoTT or univalence; a context with several holes; anything at N.

**Choices made here.**
- *The formers' lemmas are stated at the atoms of one assignment*, as #550's formers carry them,
  each with the sorts of its atoms; the fixed-typing theorems are carried there and back by the
  library's typing lemmas, rather than restated.
- *(a) and (b) are two inductions*: (b)'s needs (a) for the inner results, which it reads off
  `sends_caseArrow`.
- *Totality reads #550's existence proof* (`CopairContext.exists_sends`) as it is: a restricted
  context is a context of #550's grammar.

**Choice.** Every theorem here mentions a selected execution, a copairing or a context's results,
so depends on `Classical.choice` through the execution predicates, Lemma A and D1-b: all of them.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved: the five
`_holds` theorems, with their statements' items and given ids. Support, proved: the formers'
lemmas, `compositeExecution_of_selected`, `selectedComposite_caseArrow` and
`selectedComposite_equivC` (G1.comp, given S0.* and S1.wire), `pairingExecution_of_selected`,
`selectedPairing_caseArrow` and `selectedPairing_equivC` (G1.comp, given S0.*, S1.syntax and
S1.wire), `copairOf_caseArrow_at` and `copairOf_equivC_at` (G1.comp, given S0.* and S1.syntax);
and the inductions, `sends_perStarArrow`, `sends_caseArrow` and `sends_equivC` (G1.comp, given
S0.*, S1.syntax and S1.wire).

**Imports.** `CaseTyped.CaseDefinedContexts`, for the statements, `FixedCaseDefined` and
`RestrictedContextEquiv`. `CaseTyped.CaseArrowContextProofs`, for #550's
`CopairContext.exists_sends`. Each module whose theorems are used, imported by name rather than
reached through another module: `CaseTyped.Composition` (Lemma A and its congruence),
`CaseTyped.ProductPairing` (the pairing's closure, congruence and conservativity),
`CaseTyped.Coproducts` (the copairing's closure and congruence), `CaseTyped.CutDischarge` (the
composites' conservativity), `CaseTyped.ArrowCategory` (the typing lemmas and #498's comparison),
`CaseTyped.ArrowPlacement` (`perStarArrow_of_rcShaped`), `CaseTyped.InternalCompleteness`
(`exists_occurs_of_rcShaped`), `CaseTyped.ContextualCongruenceProofs` (`keyedJoin_of_selected`),
`CaseTyped.PairingContextProofs` (`selectedPairingsExist_holds`) and
`CaseTyped.CoproductContextProofs` (`CoproductContexts.copairOf_perStarArrow_typing`). No
calibration module, and neither `CaseTyped.ConstantArrowsAt` nor `CaseTyped.ArrowQuotientNoInitial`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CaseDefinedContexts

/-! ## The six formers on case-defined arrows, at the atoms of one assignment -/

section Formers

variable {κ : Nat → Option (CaseSort genSignature.Base)}

/-- **A selected composite of two case-defined arrows is a composite** (support; ledger G1.comp,
given S0.* and S1.wire): both have a star (`exists_occurs_of_rcShaped`) and are per-star arrows
(`perStarArrow_of_rcShaped`), so #512's nonempty conservativity applies
(`selectedConservativeNonempty_holds`). No `HMGU`. -/
theorem compositeExecution_of_selected {a b c : Nat} {A B : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) {f g E : RawConstellation signature}
    (hf : CaseArrow κ a b f) (hg : CaseArrow κ b c g) (hE : SelectedCompositeExecution b f g E) :
    CompositeExecution b f g E :=
  ((selectedConservativeNonempty_holds b f g
      (PlainArrowShape.of_perStarArrow (perStarArrow_of_rcShaped ha hf.1.toRcShaped))
      (PlainArrowShape.of_perStarArrow (perStarArrow_of_rcShaped hb hg.1.toRcShaped))
      (exists_occurs_of_rcShaped hf.1.toRcShaped) (exists_occurs_of_rcShaped hg.1.toRcShaped)).2
    E).mp hE

/-- **Every selected composite of two case-defined arrows is case-defined** (support; ledger
G1.comp, given S0.* and S1.wire): it is a composite (`compositeExecution_of_selected`), and every
composite of `f : A → B` and `g : B → C` is a case-defined arrow `A → C` (Lemma A,
`compositionLemmaA_holds`). For every selected composite; no `HMGU`. -/
theorem selectedComposite_caseArrow {a b c : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C) {f g E : RawConstellation signature}
    (hf : CaseArrow κ a b f) (hg : CaseArrow κ b c g) (hE : SelectedCompositeExecution b f g E) :
    CaseArrow κ a c E :=
  ((compositionLemmaA_holds κ a b c A B C ha hb hc f g hf hg).2 E
    (compositeExecution_of_selected ha hb hf hg hE)).1

/-- **Selected composition respects `≃_c` on the case-defined arrows** (support; ledger G1.comp,
given S0.* and S1.wire): for case-defined `f ≃_c f'` and `g ≃_c g'`, every selected composite of
`f` and `g` is `≃_c` to every selected composite of `f'` and `g'`: they are composites
(`compositeExecution_of_selected`), and `compositionCongr_holds` applies. No `HMGU`. -/
theorem selectedComposite_equivC {a b c : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C)
    {f f' g g' E E' : RawConstellation signature} (hf : CaseArrow κ a b f)
    (hf' : CaseArrow κ a b f') (hg : CaseArrow κ b c g) (hg' : CaseArrow κ b c g')
    (hff : EquivC (arrowLocation κ a b) f f') (hgg : EquivC (arrowLocation κ b c) g g')
    (hE : SelectedCompositeExecution b f g E) (hE' : SelectedCompositeExecution b f' g' E') :
    EquivC (arrowLocation κ a c) E E' :=
  compositionCongr_holds κ a b c A B C ha hb hc f f' g g' hf hf' hg hg' hff hgg E E'
    (compositeExecution_of_selected ha hb hf hg hE)
    (compositeExecution_of_selected ha hb hf' hg' hE')

/-- **A selected pairing of two case-defined arrows is a pairing, at the fixed typing** (support;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): the pairing's cut atom is immaterial, by
definition, so the selected pairing at the atom `a` is the selected pairing at `0`; the two arrows,
carried to the fixed typings (`caseArrow_arrowTyping_iff`), are per-star arrows with a star, so
#527's nonempty conservativity applies (`selectedPairingExecution_iff`). No `HMGU`. -/
theorem pairingExecution_of_selected {a b c : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C) {f g E : RawConstellation signature}
    (hf : CaseArrow κ a b f) (hg : CaseArrow κ a c g) (hE : SelectedPairingExecution a f g E) :
    PairingExecution 0 f g E := by
  have hf₀ := ((caseArrow_arrowTyping_iff ha hb).mp hf).1.toRcShaped
  have hg₀ := ((caseArrow_arrowTyping_iff ha hc).mp hg).1.toRcShaped
  have hE₀ : SelectedPairingExecution 0 f g E := hE
  exact (selectedPairingExecution_iff (κ₁ := arrowTyping A B) (κ₂ := arrowTyping A C)
    SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl (perStarArrow_of_rcShaped rfl hf₀)
    (exists_occurs_of_rcShaped hf₀) rfl rfl (perStarArrow_of_rcShaped rfl hg₀)
    (exists_occurs_of_rcShaped hg₀)).mp hE₀

/-- **Every selected pairing of two case-defined arrows is case-defined** (support; ledger
G1.comp, given S0.*, S1.syntax and S1.wire): for case-defined `f : A → B` at `(a, b)` and
`g : A → C` at `(a, c)`, every selected pairing is a pairing at the fixed typing
(`pairingExecution_of_selected`), which is a case-defined arrow `A → B × C`
(`pairing_caseArrow_arrowTyping`), carried to `(a, d)`. For every selected pairing; no `HMGU`. -/
theorem selectedPairing_caseArrow {a b c d : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C) (hd : κ d = some (.prod B C))
    {f g E : RawConstellation signature} (hf : CaseArrow κ a b f) (hg : CaseArrow κ a c g)
    (hE : SelectedPairingExecution a f g E) : CaseArrow κ a d E :=
  (caseArrow_arrowTyping_iff ha hd).mpr
    (pairing_caseArrow_arrowTyping ((caseArrow_arrowTyping_iff ha hb).mp hf)
      ((caseArrow_arrowTyping_iff ha hc).mp hg) (pairingExecution_of_selected ha hb hc hf hg hE)).1

/-- **Selected pairing respects `≃_c` on the case-defined arrows** (support; ledger G1.comp,
given S0.*, S1.syntax and S1.wire): for case-defined `f ≃_c f'` at `(a, b)` and `g ≃_c g'` at
`(a, c)`, every selected pairing of `f` and `g` is `≃_c`, at `(a, d)`, to every selected pairing of
`f'` and `g'`: they are pairings at the fixed typing (`pairingExecution_of_selected`), where
`pairing_congr_arrowTyping` applies; the locations are the fixed typing's
(`arrowLocation_arrowTyping`). No `HMGU`. -/
theorem selectedPairing_equivC {a b c d : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some A) (hb : κ b = some B) (hc : κ c = some C) (hd : κ d = some (.prod B C))
    {f f' g g' E E' : RawConstellation signature} (hf : CaseArrow κ a b f)
    (hf' : CaseArrow κ a b f') (hg : CaseArrow κ a c g) (hg' : CaseArrow κ a c g')
    (hff : EquivC (arrowLocation κ a b) f f') (hgg : EquivC (arrowLocation κ a c) g g')
    (hE : SelectedPairingExecution a f g E) (hE' : SelectedPairingExecution a f' g' E') :
    EquivC (arrowLocation κ a d) E E' := by
  rw [arrowLocation_arrowTyping ha hb] at hff
  rw [arrowLocation_arrowTyping ha hc] at hgg
  rw [arrowLocation_arrowTyping ha hd]
  exact pairing_congr_arrowTyping ((caseArrow_arrowTyping_iff ha hb).mp hf)
    ((caseArrow_arrowTyping_iff ha hb).mp hf') ((caseArrow_arrowTyping_iff ha hc).mp hg)
    ((caseArrow_arrowTyping_iff ha hc).mp hg') hff hgg
    (pairingExecution_of_selected ha hb hc hf hg hE)
    (pairingExecution_of_selected ha hb hc hf' hg' hE')

/-- **Every copairing of two case-defined arrows is case-defined, at the atoms of one
assignment** (support; ledger G1.comp, given S0.* and S1.syntax): for case-defined `f : B → A` at
`(a, b)` and `g : C → A` at `(c, b)`, every copairing is a case-defined arrow `B + C → A` at
`(e, b)`: `copairOf_caseArrow`, at the fixed typings, carried there and back
(`caseArrow_arrowTyping_iff`). For every indexing of its stars; no `HMGU`. -/
theorem copairOf_caseArrow_at {a c e b : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some B) (hc : κ c = some C) (he : κ e = some (.sum B C)) (hb : κ b = some A)
    {f g E : RawConstellation signature} (hf : CaseArrow κ a b f) (hg : CaseArrow κ c b g)
    (hE : CopairOf (rootSite 0) f g E) : CaseArrow κ e b E :=
  (caseArrow_arrowTyping_iff he hb).mpr
    (copairOf_caseArrow ((caseArrow_arrowTyping_iff ha hb).mp hf)
      ((caseArrow_arrowTyping_iff hc hb).mp hg) hE).1

/-- **Copairing respects `≃_c` on the case-defined arrows, at the atoms of one assignment**
(support; ledger G1.comp, given S0.* and S1.syntax): for case-defined `f ≃_c f'` at `(a, b)` and
`g ≃_c g'` at `(c, b)`, every copairing of `f` and `g` is `≃_c`, at `(e, b)`, to every copairing of
`f'` and `g'`: `copairOf_congr` at the fixed typings, whose locations are the assignment's
(`arrowLocation_arrowTyping`). No `HMGU`. -/
theorem copairOf_equivC_at {a c e b : Nat} {A B C : CaseSort genSignature.Base}
    (ha : κ a = some B) (hc : κ c = some C) (he : κ e = some (.sum B C)) (hb : κ b = some A)
    {f f' g g' E E' : RawConstellation signature} (hf : CaseArrow κ a b f)
    (hf' : CaseArrow κ a b f') (hg : CaseArrow κ c b g) (hg' : CaseArrow κ c b g')
    (hff : EquivC (arrowLocation κ a b) f f') (hgg : EquivC (arrowLocation κ c b) g g')
    (hE : CopairOf (rootSite 0) f g E) (hE' : CopairOf (rootSite 0) f' g' E') :
    EquivC (arrowLocation κ e b) E E' := by
  rw [arrowLocation_arrowTyping ha hb] at hff
  rw [arrowLocation_arrowTyping hc hb] at hgg
  rw [arrowLocation_arrowTyping he hb]
  exact copairOf_congr ((caseArrow_arrowTyping_iff ha hb).mp hf)
    ((caseArrow_arrowTyping_iff ha hb).mp hf') ((caseArrow_arrowTyping_iff hc hb).mp hg)
    ((caseArrow_arrowTyping_iff hc hb).mp hg') hff hgg hE hE'

end Formers

/-! ## Part 1: every result of a context is typed -/

section Typed

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F : RawConstellation signature}

/-- **Every result of a context of #550's grammar on a per-star arrow is a per-star arrow at its
target atoms, which have sorts** (support; ledger G1.comp, given S0.*, S1.syntax and S1.wire): by
induction on the context, as #550's `CopairContext.exists_sends`, but for every result: the hole
sends `F` to `F` alone; a selected composite of per-star arrows is one (`keyedJoin_of_selected`);
a selected pairing is one (#537's `selectedPairingsExist_holds`, its second clause, which takes no
`HMGU`); and a copairing is one at the sum (`CoproductContexts.copairOf_perStarArrow_typing`). The
sorts of the target atoms are the formers'. No `HMGU`. -/
theorem sends_perStarArrow (ha : κ a = some A) (hb : κ b = some B) (hF : PerStarArrow κ a b F) :
    ∀ {a' b' : Nat} (C : CaseArrowContexts.CopairContext κ a b a' b')
      {E : RawConstellation signature}, C.Sends F E →
        ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ PerStarArrow κ a' b' E := by
  intro a' b' C
  induction C with
  | hole =>
      intro E hE
      have e : E = F := hE
      rw [e]
      exact ⟨A, B, ha, hb, hF⟩
  | compLeft x U p hx hp C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := ih h₁
      exact ⟨U, B', hx, hb', (keyedJoin_of_selected hx ha' hb' hp hE₁ hE).1⟩
  | compRight c V h hc hh C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := ih h₁
      exact ⟨A', V, ha', hc, (keyedJoin_of_selected ha' hb' hc hE₁ hh hE).1⟩
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', -, hE₁⟩ := ih h₁
      exact ⟨A', .prod B'' V, ha', hd,
        ((selectedPairingsExist_holds κ _ _ c d A' B'' V ha' hb'' hc hd E₁ G hE₁ hG).2 E hE).1⟩
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', -, hE₁⟩ := ih h₁
      exact ⟨A', .prod V B'', ha', hd,
        ((selectedPairingsExist_holds κ _ c _ d A' V B'' ha' hc hb'' hd G E₁ hG hE₁).2 E hE).1⟩
  | copairLeft c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := ih h₁
      exact ⟨.sum B₀ C₀, B', he, hb',
        CoproductContexts.copairOf_perStarArrow_typing ha₀ hb' hc hb' he hb' hE₁ hg hE⟩
  | copairRight c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro E ⟨E₁, h₁, hE⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := ih h₁
      exact ⟨.sum C₀ B₀, B', he, hb',
        CoproductContexts.copairOf_perStarArrow_typing hc hb' ha₀ hb' he hb' hg hE₁ hE⟩

end Typed

/-- **Every result is typed, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire; the statement `copairContextResultsTyped`): `sends_perStarArrow`. No `HMGU`. -/
theorem copairContextResultsTyped_holds : copairContextResultsTyped :=
  fun _ _ _ _ _ ha hb _ hF _ _ C _ hE => sends_perStarArrow ha hb hF C hE

/-! ## Part 2: the restricted grammar -/

section Restricted

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **Every result of a restricted context on a case-defined arrow is case-defined, at target
atoms that have sorts** (support; ledger G1.comp, given S0.*, S1.syntax and S1.wire): by induction
on the context; the hole sends `F` to `F` alone, and each former's fixed arrow is case-defined
(`FixedCaseDefined`), so its results on the inner context's results are
(`selectedComposite_caseArrow`, `selectedPairing_caseArrow`, `copairOf_caseArrow_at`). For every
result; no `HMGU`. -/
theorem sends_caseArrow (ha : κ a = some A) (hb : κ b = some B) {F : RawConstellation signature}
    (hF : CaseArrow κ a b F) :
    ∀ {a' b' : Nat} (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
      ∀ {E : RawConstellation signature}, C.Sends F E →
        ∃ A' B', κ a' = some A' ∧ κ b' = some B' ∧ CaseArrow κ a' b' E := by
  intro a' b' C
  induction C with
  | hole =>
      intro _ E hE
      have e : E = F := hE
      rw [e]
      exact ⟨A, B, ha, hb, hF⟩
  | compLeft x U p hx hp C ih =>
      rintro ⟨hpc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := ih hC h₁
      exact ⟨U, B', hx, hb', selectedComposite_caseArrow hx ha' hb' hpc hE₁ hE⟩
  | compRight c V h hc hh C ih =>
      rintro ⟨hhc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := ih hC h₁
      exact ⟨A', V, ha', hc, selectedComposite_caseArrow ha' hb' hc hE₁ hhc hE⟩
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      rintro ⟨hGc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', -, hE₁⟩ := ih hC h₁
      exact ⟨A', .prod B'' V, ha', hd, selectedPairing_caseArrow ha' hb'' hc hd hE₁ hGc hE⟩
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      rintro ⟨hGc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨A', B', ha', -, hE₁⟩ := ih hC h₁
      exact ⟨A', .prod V B'', ha', hd, selectedPairing_caseArrow ha' hc hb'' hd hGc hE₁ hE⟩
  | copairLeft c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro ⟨hgc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := ih hC h₁
      exact ⟨.sum B₀ C₀, B', he, hb', copairOf_caseArrow_at ha₀ hc he hb' hE₁ hgc hE⟩
  | copairRight c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro ⟨hgc, hC⟩ E ⟨E₁, h₁, hE⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := ih hC h₁
      exact ⟨.sum C₀ B₀, B', he, hb', copairOf_caseArrow_at hc ha₀ he hb' hgc hE₁ hE⟩

/-- **Every result of a restricted context on one of two `≃_c` case-defined arrows is `≃_c` to
every result of it on the other** (support; ledger G1.comp, given S0.*, S1.syntax and S1.wire): by
induction on the context; at the hole, `F ≃_c F'`; at a former, the inner results are
case-defined (`sends_caseArrow`) and `≃_c` (the induction), the fixed arrow is case-defined and
`≃_c` to itself, and the former respects `≃_c` (`selectedComposite_equivC`,
`selectedPairing_equivC`, `copairOf_equivC_at`). For every pair of results; no `HMGU`. -/
theorem sends_equivC (ha : κ a = some A) (hb : κ b = some B) {F F' : RawConstellation signature}
    (hF : CaseArrow κ a b F) (hF' : CaseArrow κ a b F') (hFF : EquivC (arrowLocation κ a b) F F') :
    ∀ {a' b' : Nat} (C : CaseArrowContexts.CopairContext κ a b a' b'), FixedCaseDefined C →
      ∀ {E E' : RawConstellation signature}, C.Sends F E → C.Sends F' E' →
        EquivC (arrowLocation κ a' b') E E' := by
  intro a' b' C
  induction C with
  | hole =>
      intro _ E E' hE hE'
      have e : E = F := hE
      have e' : E' = F' := hE'
      rw [e, e']
      exact hFF
  | compLeft x U p hx hp C ih =>
      rintro ⟨hpc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact selectedComposite_equivC hx ha' hb' hpc hpc hE₁ hE₁' (fun _ _ => Iff.rfl)
        (ih hC h₁ h₁') hE hE'
  | compRight c V h hc hh C ih =>
      rintro ⟨hhc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨A', B', ha', hb', hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact selectedComposite_equivC ha' hb' hc hE₁ hE₁' hhc hhc (ih hC h₁ h₁')
        (fun _ _ => Iff.rfl) hE hE'
  | pairLeft c d B'' V G hb'' hc hd hG C ih =>
      rintro ⟨hGc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨A', -, ha', -, hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact selectedPairing_equivC ha' hb'' hc hd hE₁ hE₁' hGc hGc (ih hC h₁ h₁')
        (fun _ _ => Iff.rfl) hE hE'
  | pairRight c d B'' V G hb'' hc hd hG C ih =>
      rintro ⟨hGc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨A', -, ha', -, hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact selectedPairing_equivC ha' hc hb'' hd hGc hGc hE₁ hE₁' (fun _ _ => Iff.rfl)
        (ih hC h₁ h₁') hE hE'
  | copairLeft c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro ⟨hgc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact copairOf_equivC_at ha₀ hc he hb' hE₁ hE₁' hgc hgc (ih hC h₁ h₁')
        (fun _ _ => Iff.rfl) hE hE'
  | copairRight c e B₀ C₀ g ha₀ hc he hg C ih =>
      rintro ⟨hgc, hC⟩ E E' ⟨E₁, h₁, hE⟩ ⟨E₁', h₁', hE'⟩
      obtain ⟨-, B', -, hb', hE₁⟩ := sends_caseArrow ha hb hF C hC h₁
      obtain ⟨-, -, -, -, hE₁'⟩ := sends_caseArrow ha hb hF' C hC h₁'
      exact copairOf_equivC_at hc ha₀ he hb' hgc hgc hE₁ hE₁' (fun _ _ => Iff.rfl)
        (ih hC h₁ h₁') hE hE'

end Restricted

/-- **(a) Closure, proved: the conjecture's first clause holds as stated** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; the statement `restrictedClosure`): `sends_caseArrow`.
For every supplied result; no `HMGU`. -/
theorem restrictedClosure_holds : restrictedClosure :=
  fun _ _ _ _ _ ha hb _ hF _ _ C hC _ hE => sends_caseArrow ha hb hF C hC hE

/-- **(b) `≃_c` is kept, proved: the conjecture's second clause holds as stated** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the statement `restrictedEquivC`):
`sends_equivC`. For every pair of supplied results; no `HMGU`. -/
theorem restrictedEquivC_holds : restrictedEquivC :=
  fun _ _ _ _ _ ha hb _ _ hF hF' hFF _ _ C hC _ _ hE hE' =>
    sends_equivC ha hb hF hF' hFF C hC hE hE'

/-- **(c) Totality, proved: the conjecture's third clause holds as stated** (generated; ledger
G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the statement `restrictedTotality`): a
case-defined arrow is a per-star arrow (`perStarArrow_of_rcShaped`), and every context of #550's
grammar sends a per-star arrow to some constellation under `HMGU` (#550's
`CopairContext.exists_sends`); a restricted context is one. `HMGU` enters here only. -/
theorem restrictedTotality_holds : restrictedTotality := fun hMGU _ _ _ _ _ ha hb _ hF _ _ C _ =>
  let ⟨E, hE, _⟩ :=
    CaseArrowContexts.CopairContext.exists_sends hMGU ha hb (perStarArrow_of_rcShaped ha
      hF.1.toRcShaped) C
  ⟨E, hE⟩

/-- **The consequence, proved: on the case-defined arrows the restricted contextual relation is
`≃_c`, and at the fixed typing the kernel of #498's comparison with functions** (generated; ledger
G1.eqc, given S0.*, S1.syntax and S1.wire; the statement `restrictedContextEquivIsEquivC`):
1. (⇐) is (b), `restrictedEquivC_holds`; (⇒) is the hole, a restricted context with no fixed
   arrow, which sends each arrow to itself alone;
2. at `arrowTyping A B`, 1 with #498's `CaseHom.ofRep_eq_ofRep_iff` (two representatives have one
   class iff they are `≃_c`) and `CaseHom.toFun_injective` (two classes with one function are one).

No `HMGU`: neither direction asks a result to exist. -/
theorem restrictedContextEquivIsEquivC_holds : restrictedContextEquivIsEquivC := by
  have h1 : ∀ (κ : Nat → Option (CaseSort genSignature.Base)) (a b : Nat)
      (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
      ∀ F F', CaseArrow κ a b F → CaseArrow κ a b F' →
        (RestrictedContextEquiv κ a b F F' ↔ EquivC (arrowLocation κ a b) F F') :=
    fun κ a b A B ha hb F F' hF hF' =>
      ⟨fun h => h a b .hole trivial F F' rfl rfl,
        fun h _ _ C hC _ _ hE hE' => sends_equivC ha hb hF hF' h C hC hE hE'⟩
  refine ⟨h1, fun A B f f' => ?_⟩
  rw [h1 (arrowTyping A B) 0 1 A B rfl rfl f.1 f'.1 f.2 f'.2, ← CaseHom.ofRep_eq_ofRep_iff]
  exact ⟨fun h => congrArg CaseHom.toFun h, fun h => CaseHom.toFun_injective h⟩

end CaseDefinedContexts

end TranscendentalSyntax.MLL.CaseTyped
