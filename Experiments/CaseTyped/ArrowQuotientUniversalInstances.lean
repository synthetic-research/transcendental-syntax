import Experiments.CaseTyped.ArrowQuotientUniversalProofs

/-!
# R_c⁺: the universal properties at the generated types, and their preservation by the embedding

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the last two targets of
`CaseTyped.ArrowQuotientUniversal`, the instances over any sort signature that its review asks for
(the review of #551, 6175459804, item 6: "Prove the embedding preserves the universal structures
against arbitrary target objects, not merely via full faithfulness"; the review of #548,
6173764333, item 6: "make terminal/product/coproduct constructions genuinely signature-general
before instantiating them at generated types and N").

**What it proves.**
- *At the generated types* (`generated_holds`): the owner's constructions at `genSignature` are
  `CaseHom`'s. The class of the arrow `A → 1`, the injections', the projections' and copairing are
  `CaseHom.toUnit`, `CaseHom.inl`, `CaseHom.inr`, `CaseHom.fst`, `CaseHom.snd` and
  `CaseHom.copair` by `rfl`: one constellation, the written-out syntax, and the same quotient. The
  owner's pairing, chosen from existence on the classes, is `CaseHom.pair hMGU`, chosen from
  existence for every representative, as classes and not by `rfl`: every actual pairing execution
  computes the owner's class (`pair_ofRep`), `CaseHom.pair`'s among them. With it,
  `caseArrowCategory_universal`: #498's bundled category has `CaseHom`'s terminal object,
  coproducts and products as the owner's theorem at `genSignature`, `caseArrowCategory hMGU` being
  the owner's category there by definition. `CaseHom`'s constructions and theorems are unchanged.
- *Preservation by the embedding of the generated types, against every object*
  (`preservation_holds`), over every sort signature with a sort oracle, a code of its sorts and a
  closed value of each sort, at every proof of the two statements that the embedding's map
  (`arrowQuotientLift`) reads:
  - the map sends the arrow `A → 1`, the injections and the projections to the same at the lifted
    sorts, by `rfl`, the image of a class being the class of the same constellation; copairing to
    copairing, by `rfl` on representatives; and pairing to pairing, by `pair_ofRep` at `S`, the
    pairing execution chosen at the generated types being one at `S`, `PairingExecution` reading no
    signature;
  - in the owner's category at `S`, at every proof of its hypotheses and with pairings on the
    classes, the lift of `1` is terminal, the images of the injections a coproduct and the images
    of the projections a product, relative to every sort of `S`, those outside the image of the
    lift included. These are `isTerminal`, `isCoprod` and `isProd` at `S`, proved from `S`'s own
    constructions against all of `S`'s objects; full faithfulness, which gives bijections of
    hom-sets between lifted sorts only, is not used.

**Source contract.** `CaseTyped.ArrowQuotientUniversal`'s: the reviews of #551 (6175459804), item 6,
of #548 (6173764333), item 6, and of #542 (6171532939), item 6 ("The FullyFaithfulTransfer
universal-property lemmas compare relative test objects: they do not automatically show a finite
product/terminal/coproduct stays universal against all N-containing test objects. Prove
preservation against the full target domain using signature-general constructors, rather than
infer it just from full faithfulness"); IK's report, l. 445, "M_c^gen is the full subcategory of
M_c^N on the finite types". The generated types' constructions are `CaseTyped.TerminalObject`'s,
`CaseTyped.Coproducts`' and `CaseTyped.ProductUniversal`'s; the embedding is
`CaseTyped.GeneratedEmbeddingTargets`'.

**What is not claimed.**
- *A categorical equivalence*, or that the image of the embedding is replete or essentially
  surjective: at N it is not (`Naturals.generatedEmbeddingNotEssentiallySurjective`).
- *Preservation of anything else*: no exponential, no initial object (none exists), no
  distributivity, no limit or colimit but these three.
- *That `CaseHom.pair hMGU` and the owner's pairing choose one constellation*: they choose by two
  existence statements, and are one class.
- *Anything about dependent or higher types, identity types or univalence.*

**Choices made here.**
- *Preservation is stated on the classes of the generated types' constructions*, read through the
  map, and proved by the constructions at `S`, which the map sends them to; the universal
  properties quantify over every sort of `S` (`fun _ => True`).
- *The instance at the generated types is the owner's theorem with `genSignature`'s sort oracle,
  code and values*, `SortOracle.gen`, `SortCode.gen` and `isValue_genValue`.

**Choice.** `Classical.choice` enters through the statements, which mention executions, through the
owner's universal properties and through `CaseHom.pair`'s choice. Every declaration here uses it.

**Ledger** (plan §4). Scope: base. Generated here: `generated_holds` and
`caseArrowCategory_universal` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU);
`preservation_holds` (G3.PM, given S0.*, S1.syntax and S1.wire). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientUniversalProofs`, for the owner's universal properties
(`isTerminal`, `isCoprod`, `isProd`, `pair_ofRep`, `category_holds`, `injections_at`,
`projections_at`) and, through `CaseTyped.ArrowQuotientUniversal`, the statements, the generated
types' constructions (`CaseHom.toUnit`, `CaseHom.inl`, `CaseHom.inr`, `CaseHom.copair`,
`CaseHom.fst`, `CaseHom.snd`, `CaseHom.pair`, `CaseArrowRep.pair_spec`) and the embedding
(`arrowQuotientLift`, `arrowQuotientLiftRep`). No module of an extension and no calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ArrowQuotientUniversal

/-! ## At the generated types -/

/-- **`generated`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
the review of #548, 6173764333, item 6): at `genSignature`, the class of the arrow `A → 1`, the
injections', the projections' and copairing are `CaseHom`'s by `rfl`, one constellation in one
quotient; pairing is `CaseHom.pair hMGU` as classes, `CaseHom.pair`'s chosen execution being a
pairing execution of the representatives, which computes the owner's class (`pair_ofRep`). -/
theorem generated_holds : generated :=
  ⟨fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
    fun hMGU hpc hpk _ _ _ p q => Quotient.inductionOn₂ p q fun f g =>
      pair_ofRep hpc hpk SortOracle.gen SortCode.gen isValue_genValue f g
        (CaseArrowRep.pair_spec hMGU f g)⟩

/-- **#498's bundled category has `CaseHom`'s terminal object, coproducts and products, as the
owner's theorem at the generated types** (generated; ledger G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU): `category_holds` at `genSignature`, `SortOracle.gen`, `SortCode.gen` and
`isValue_genValue`, `caseArrowCategory hMGU` being `arrowQuotientCategory` there by definition and
`CaseHom.inl`, `CaseHom.inr`, `CaseHom.fst`, `CaseHom.snd` the owner's classes (`generated_holds`).
So `caseArrowCategory_isTerminal`, `caseArrowCategory_isCoprod` and `caseArrowCategory_isProd`,
which are unchanged, are instances of the owner's statement. -/
theorem caseArrowCategory_universal (hMGU : HMGU) :
    (caseArrowCategory hMGU).IsTerminal (fun _ => True) (.one : CaseSort genSignature.Base) ∧
      (∀ B C : CaseSort genSignature.Base,
        (caseArrowCategory hMGU).IsCoprod (fun _ => True) (CaseHom.inl B C) (CaseHom.inr B C)) ∧
      ∀ B C : CaseSort genSignature.Base,
        (caseArrowCategory hMGU).IsProd (fun _ => True) (CaseHom.fst B C) (CaseHom.snd B C) :=
  have h := category_holds genSignature SortOracle.gen SortCode.gen genValue isValue_genValue hMGU
  ⟨h.1, fun B C => h.2.1 (injections_at isValue_genValue) B C,
    fun B C => h.2.2 (projections_at isValue_genValue) B C⟩

/-! ## Preservation by the embedding, against every object -/

/-- **`preservation`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax and S1.wire; the
review of #551, 6175459804, item 6; the review of #542, 6171532939, item 6): over every sort
signature with a sort oracle, a code of its sorts and a closed value of each sort, at every proof
of the two statements that the embedding's map reads:
- the map sends the arrow `A → 1`, the injections and the projections to the same at the lifted
  sorts, by `rfl`; copairing to copairing, by `rfl` on representatives; and pairing to pairing:
  the pairing execution chosen at the generated types, of some representatives of the two classes,
  is a pairing execution of their images, which computes the pairing class at `S` (`pair_ofRep`);
- in the owner's category at `S`, the lift of `1`, the images of the injections and the images of
  the projections are terminal, a coproduct and a product relative to every sort of `S`, by
  `isTerminal`, `isCoprod` and `isProd` at the lifted sorts: proved in the category at `S`, from its
  own constructions, against all its objects, and not from the embedding's full faithfulness. -/
theorem preservation_holds : preservation := by
  intro S O K d hd ha he
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ _ _ p q => Quotient.inductionOn₂ p q fun _ _ => rfl, ?_, ?_⟩
  · intro hpc₀ hpk₀ hpc hpk A B C p q
    refine Quotient.inductionOn₂ p q fun f g => ?_
    obtain ⟨f₀, g₀, hf₀, hg₀, hP₀⟩ := Classical.choose_spec
      (hpc₀ A B C (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g))
    have e₁ : arrowQuotientLift ha he (ArrowQuotientHom.ofRep f) =
        ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha f₀) := by
      rw [← hf₀]
      rfl
    have e₂ : arrowQuotientLift ha he (ArrowQuotientHom.ofRep g) =
        ArrowQuotientHom.ofRep (arrowQuotientLiftRep ha g₀) := by
      rw [← hg₀]
      rfl
    show arrowQuotientLift ha he (pair hpc₀ hpk₀ (ArrowQuotientHom.ofRep f)
        (ArrowQuotientHom.ofRep g)) =
      pair hpc hpk (arrowQuotientLift ha he (ArrowQuotientHom.ofRep f))
        (arrowQuotientLift ha he (ArrowQuotientHom.ofRep g))
    rw [e₁, e₂, pair_ofRep hpc hpk O K hd (arrowQuotientLiftRep ha f₀)
      (arrowQuotientLiftRep ha g₀) hP₀]
    rfl
  · intro _ _ hpc hι hex hA hc hl
    exact ⟨isTerminal O hd hι hex hA hc hl,
      fun B C => isCoprod (injections_at hd) hex hA hc O hd hι hl (liftGenSort S B)
        (liftGenSort S C),
      fun B C => isProd (projections_at hd) hpc hex hA hc O K hd hι hl (liftGenSort S B)
        (liftGenSort S C)⟩

end ArrowQuotientUniversal

end TranscendentalSyntax.MLL.CaseTyped
