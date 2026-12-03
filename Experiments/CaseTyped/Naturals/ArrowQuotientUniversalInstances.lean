import Experiments.CaseTyped.ArrowQuotientUniversalInstances
import Experiments.CaseTyped.GeneratedEmbedding
import Experiments.CaseTyped.Naturals.Category
import Experiments.CaseTyped.Naturals.Targets

/-!
# R_c⁺ with N: the terminal object, products and coproducts of `M_c^N`, from the quotient owner

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's three targets on the universal
properties of `M_c^N` (`CaseTyped.Naturals.Targets`: `terminalNat`, `coproductsNat`,
`productsNat`), as they are stated, from the quotient owner's theorems over any sort signature
(`CaseTyped.ArrowQuotientUniversalProofs`) at N's signature, sort oracle (`natOracle`), code
(`SortCode.nat`) and values (`isValue_natValue`): the review of #551's item 6 (6175459804), and the
review of #548's (6173764333, item 6: "make terminal/product/coproduct constructions genuinely
signature-general before instantiating them at generated types and N"). It also states the
preservation by the embedding of the generated types at N, against N itself as a test object.

**What it proves.**
- *`terminalNat`* (`arrowQuotientUniversal_terminalNat`): at every assignment of `A` and `1` to two
  atoms, the written-out `!_A` is the arrow `A → 1`, case-defined, and every case-defined arrow
  there is `≃_c` to it: the owner's `caseArrow_toUnitArrow` and `equivC_toUnitArrow_of_member` at
  N, carried to the assignment by the typing transport (`arrowQuotientCaseArrow_typing_iff`,
  `arrowQuotientLocation_typing`). No `HMGU`.
- *`coproductsNat`* (`arrowQuotientUniversal_coproductsNat`): the written-out injections are the
  owner's, case-defined at every assignment; for case-defined `f` and `g` the written-out
  copairing is case-defined (`copairOf_caseArrow`), each of its composites with an injection, cut
  at any atom, is `≃_c` to `f`, or `g` (`copairOf_beta`), and every case-defined `k` with one such
  composite on each side is `≃_c` to it (`copairOf_eta` and `copairOf_congr`). The target's `HMGU`
  is not used: the copairing is written out and the composites are supplied.
- *`productsNat`* (`arrowQuotientUniversal_productsNat`): the written-out projections are the
  owner's, case-defined; for case-defined `f` and `g` a joint refinement exists under the target's
  `HMGU` (`exists_jointRefinement_rep`), and every one is case-defined with the pairing's relation
  (`jointRefinement_caseArrow`), so β (`pairRel_beta`) and uniqueness (`pairRel_unique`) hold of
  it. `HMGU` is used for the existence of the joint refinement only.
- *Preservation at N* (`arrowQuotientUniversal_preservationNat`): with `HMGU`, in `M_c^N`
  (`natCaseArrowCategory hMGU`), the lift of the generated types' `1`, the images of their
  injections and the images of their projections are terminal, a coproduct and a product,
  relative to every type of `M_c^N`: the owner's `preservation_holds` at N. And against N itself
  (`arrowQuotientUniversal_preservationAtNat`): N has exactly one class into the lift of `1`; two
  classes out of lifted `B` and `C` into N have exactly one copairing class; two classes from N
  into them have exactly one pairing class.

**Source contract.** P3's targets, `CaseTyped.Naturals.Targets` ll. 1026–1086, from IK's report,
ll. 329–334 ("A × B is a product, with π_i and ⟨f, g⟩ the joint refinement; A + B is a coproduct,
with [f, g]; 1 is terminal"), and VIK's report, l. 183; DG's record 7283809000 §1.2, l. 66,
"!_A = [+i(x), −o(⋆)] is a pad-free PM arrow"; TFb's record 7230026267 §2, ll. 57–59. Read-only in
the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md). The review of #551
(6175459804), item 6, for preservation against arbitrary target objects; the review of #542
(6171532939), item 6: "they do not automatically show a finite product/terminal/coproduct stays
universal against all N-containing test objects".

**What is not claimed.**
- *An initial object* (none: `noInitialObject`), *distributivity* (`distributiveNat`, stated, not
  proved here), exponentials, a natural-number object, recursion or an initial algebra.
- *That the targets' `HMGU` is needed*: `terminalNat` takes none, and the proofs of
  `coproductsNat` and of the laws in `productsNat` use none; it enters `productsNat` through the
  existence of a joint refinement.
- *An equivalence of categories*: the embedding of the generated types at N is not essentially
  surjective (`generatedEmbeddingNotEssentiallySurjective`).
- *Anything about dependent or higher types, identity types or univalence.*

**Choices made here.**
- *The module is in the naturals scope*, beside P3's targets, since the base may not import a
  module of an extension; the base's `CaseTyped.ArrowQuotientUniversalInstances` holds the
  instances over any signature and at the generated types.
- *The names begin with `arrowQuotientUniversal_`*, the targets keeping theirs and their
  statements: the proofs are of the targets as stated, with no restatement.
- *The written-out syntax is read as the owner's*: `!_A` as `toUnitArrow`
  (`toUnitArrow_eq_listStar`), the injections as `injArrow` (`injArrow_false`, `injArrow_true`),
  and the projections `projFirstStar` and `projSecondStar` as `projArrow`, by definition.
- *A cut's atom is immaterial* (`arrowQuotientTypingImmaterial_holds`): the targets cut at the
  atom of the sum or the product, the owner at `1`.

**Choice.** `Classical.choice` enters through the owner's theorems, the statements' executions and
the joint refinement's construction. Every declaration here uses it.

**Ledger** (plan §4). Scope: naturals. The targets `Naturals.terminalNat`, `Naturals.coproductsNat`
and `Naturals.productsNat` are marked proved, their rows otherwise unchanged. Generated here:
`arrowQuotientUniversal_terminalNat` (G3.PM, given S0.*, S1.syntax and S3.N);
`arrowQuotientUniversal_coproductsNat` (G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and S3.N);
`arrowQuotientUniversal_productsNat`, `arrowQuotientUniversal_preservationNat` and
`arrowQuotientUniversal_preservationAtNat` (G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientUniversalInstances`, for `preservation_holds`, and through it
the owner's universal properties (`CaseTyped.ArrowQuotientUniversalProofs`), the typing transport
(`CaseTyped.ArrowQuotientProofs`), the written-out syntax (`toUnitArrow_eq_listStar`,
`injArrow_false`, `injArrow_true`, `copairOf_copairing`) and the embedding
(`arrowQuotientLiftArrows_at`, `arrowQuotientLiftEquivC_at`, `CaseTyped.GeneratedEmbedding`);
`CaseTyped.Naturals.Category`, for `natCaseArrowCategory`, and through it `natOracle`,
`SortCode.nat` and `isValue_natValue`; `CaseTyped.Naturals.Targets`, for the three targets. No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **`terminalNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax and S3.N; IK report
l. 332; DG record 7283809000 §1.2, l. 66): `!_A`, written out, is `toUnitArrow`
(`toUnitArrow_eq_listStar`); at the fixed typing it is case-defined
(`ArrowQuotientUniversal.caseArrow_toUnitArrow`) and every R_c-shaped member is `≃_c` to it
(`ArrowQuotientUniversal.equivC_toUnitArrow_of_member`), at N's sort oracle and values; both carry
to every assignment of `A` and `1` to two atoms (`arrowQuotientCaseArrow_typing_iff`,
`arrowQuotientLocation_typing`). The target as stated, with no `HMGU`. -/
theorem arrowQuotientUniversal_terminalNat : terminalNat := by
  intro κ a u A ha hu bang hbang
  obtain rfl : bang = toUnitArrow := hbang.trans toUnitArrow_eq_listStar.symm
  refine ⟨(arrowQuotientCaseArrow_typing_iff ha hu).mpr
    (ArrowQuotientUniversal.caseArrow_toUnitArrow isValue_natValue A), fun f hf => ?_⟩
  have hf' := (arrowQuotientCaseArrow_typing_iff ha hu).mp hf
  rw [arrowQuotientLocation_typing ha hu]
  exact ArrowQuotientUniversal.equivC_toUnitArrow_of_member natOracle isValue_natValue
    hf'.1.toRcShaped hf'.2

/-- **`coproductsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N; IK report ll. 331 and 334): the written-out injections are `injArrow` (`injArrow_false`,
`injArrow_true`), case-defined at the fixed typing (`ArrowQuotientUniversal.caseArrow_injArrow`);
for case-defined `f` and `g` the mediating arrow is the written-out copairing, case-defined
(`ArrowQuotientUniversal.copairOf_caseArrow`), with β for every composite
(`ArrowQuotientUniversal.copairOf_beta`), and every case-defined `k` with one composite on each side
`≃_c` to `f` and to `g` is `≃_c` to it: `k` is `≃_c` to the copairing of its two composites
(`ArrowQuotientUniversal.copairOf_eta`), which is `≃_c` to the copairing of `f` and `g`
(`ArrowQuotientUniversal.copairOf_congr`). All at N's sort oracle, code and values, carried to every
assignment by the typing transport; a cut's atom is immaterial. The target's `HMGU` is not used. -/
theorem arrowQuotientUniversal_coproductsNat : coproductsNat := by
  intro _ κ a b c s A B C ha hb hc hs ι₁ ι₂ hι₁ hι₂
  obtain rfl : ι₁ = injArrow false := hι₁.trans injArrow_false.symm
  obtain rfl : ι₂ = injArrow true := hι₂.trans injArrow_true.symm
  have hd := isValue_natValue
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat hd
  have cut : ∀ (n : Nat) (φ ψ E : RawConstellation signature),
      CompositeExecution n φ ψ E → CompositeExecution 1 φ ψ E :=
    fun n φ ψ E => (arrowQuotientTypingImmaterial_holds.2 n 1 φ ψ E).mp
  refine ⟨(arrowQuotientCaseArrow_typing_iff ha hs).mpr
      (ArrowQuotientUniversal.caseArrow_injArrow hd false A B),
    (arrowQuotientCaseArrow_typing_iff hb hs).mpr
      (ArrowQuotientUniversal.caseArrow_injArrow hd true A B), fun f g hf hg => ?_⟩
  have hf' := (arrowQuotientCaseArrow_typing_iff ha hc).mp hf
  have hg' := (arrowQuotientCaseArrow_typing_iff hb hc).mp hg
  have hβ := ArrowQuotientUniversal.copairOf_beta natOracle hd hA hf' hg'
    (copairOf_copairing (rootSite 0) f g)
  refine ⟨copairing (rootSite 0) f g, (arrowQuotientCaseArrow_typing_iff hs hc).mpr
      (ArrowQuotientUniversal.copairOf_caseArrow hd hf' hg'
        (copairOf_copairing (rootSite 0) f g)).1,
    fun E hE => ?_, fun E hE => ?_, fun k hk ⟨E₁, h₁, he₁⟩ ⟨E₂, h₂, he₂⟩ => ?_⟩
  · rw [arrowQuotientLocation_typing ha hc]
    exact hβ.1 E (cut _ _ _ _ hE)
  · rw [arrowQuotientLocation_typing hb hc]
    exact hβ.2 E (cut _ _ _ _ hE)
  · rw [arrowQuotientLocation_typing ha hc] at he₁
    rw [arrowQuotientLocation_typing hb hc] at he₂
    rw [arrowQuotientLocation_typing hs hc]
    have hk' := (arrowQuotientCaseArrow_typing_iff hs hc).mp hk
    have hE₁c := (hA A (.sum A B) C ⟨_, ArrowQuotientUniversal.caseArrow_injArrow hd false A B⟩
      ⟨k, hk'⟩ E₁ (cut _ _ _ _ h₁)).1
    have hE₂c := (hA B (.sum A B) C ⟨_, ArrowQuotientUniversal.caseArrow_injArrow hd true A B⟩
      ⟨k, hk'⟩ E₂ (cut _ _ _ _ h₂)).1
    exact (ArrowQuotientUniversal.copairOf_eta natOracle hd hA hk' (cut _ _ _ _ h₁)
      (cut _ _ _ _ h₂) (copairOf_copairing (rootSite 0) E₁ E₂)).symm.trans
      (ArrowQuotientUniversal.copairOf_congr natOracle hd hE₁c hf' hE₂c hg' he₁ he₂
        (copairOf_copairing (rootSite 0) E₁ E₂) (copairOf_copairing (rootSite 0) f g))

/-- **`productsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N; IK report l. 330, "A × B is a product, with π_i and ⟨f, g⟩ the joint refinement", and
l. 334): the written-out projections are `projArrow`, case-defined at the fixed typing
(`ArrowQuotientUniversal.caseArrow_projArrow`); for case-defined `f` and `g` a joint refinement
exists, under `HMGU` (`ArrowQuotientUniversal.exists_jointRefinement_rep`), and every one is
case-defined with the pairing's relation (`ArrowQuotientUniversal.jointRefinement_caseArrow`), so
its composites with the projections are `≃_c` to `f` and `g`
(`ArrowQuotientUniversal.pairRel_beta`), and every case-defined `k` with one composite on each side
`≃_c` to `f` and to `g` is `≃_c` to it (`ArrowQuotientUniversal.pairRel_unique`). All at N's sort
oracle, code and values, carried to every assignment by the typing transport; a cut's atom is
immaterial. `HMGU` is used for the existence of the joint refinement only. -/
theorem arrowQuotientUniversal_productsNat : productsNat := by
  intro hMGU κ a b c p A B C ha hb hc hp
  have hd := isValue_natValue
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat hd
  have cut : ∀ (n : Nat) (φ ψ E : RawConstellation signature),
      CompositeExecution n φ ψ E → CompositeExecution 1 φ ψ E :=
    fun n φ ψ E => (arrowQuotientTypingImmaterial_holds.2 n 1 φ ψ E).mp
  refine ⟨(arrowQuotientCaseArrow_typing_iff hp ha).mpr
      (ArrowQuotientUniversal.caseArrow_projArrow hd false A B),
    (arrowQuotientCaseArrow_typing_iff hp hb).mpr
      (ArrowQuotientUniversal.caseArrow_projArrow hd true A B), fun f g hf hg => ?_⟩
  have hf' := (arrowQuotientCaseArrow_typing_iff hc ha).mp hf
  have hg' := (arrowQuotientCaseArrow_typing_iff hc hb).mp hg
  refine ⟨ArrowQuotientUniversal.exists_jointRefinement_rep hMGU ⟨f, hf'⟩ ⟨g, hg'⟩,
    fun h hJR => ?_⟩
  obtain ⟨hhc, hhrel⟩ :=
    ArrowQuotientUniversal.jointRefinement_caseArrow natOracle SortCode.nat hd hf' hg' hJR
  have hβ := ArrowQuotientUniversal.pairRel_beta natOracle hd hA hf' hg' hhc hhrel
  refine ⟨(arrowQuotientCaseArrow_typing_iff hc hp).mpr hhc, fun E hE => ?_, fun E hE => ?_,
    fun k hk ⟨E₁, h₁, he₁⟩ ⟨E₂, h₂, he₂⟩ => ?_⟩
  · rw [arrowQuotientLocation_typing hc ha]
    exact hβ.1 E (cut _ _ _ _ hE)
  · rw [arrowQuotientLocation_typing hc hb]
    exact hβ.2 E (cut _ _ _ _ hE)
  · rw [arrowQuotientLocation_typing hc ha] at he₁
    rw [arrowQuotientLocation_typing hc hb] at he₂
    rw [arrowQuotientLocation_typing hc hp]
    exact ArrowQuotientUniversal.pairRel_unique natOracle hd hA hf' hg' hhc hhrel
      ((arrowQuotientCaseArrow_typing_iff hc hp).mp hk) (cut _ _ _ _ h₁) he₁ (cut _ _ _ _ h₂) he₂

/-- **The embedding of the generated types preserves the terminal object, coproducts and products
at N, against every type of `M_c^N`** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire,
L.hMGU and S3.N; the review of #551, 6175459804, item 6; the review of #542, 6171532939, item 6):
with `HMGU`, in `natCaseArrowCategory hMGU`, the lift of `1`, the images of `CaseHom.inl` and
`CaseHom.inr` under the embedding's map, and the images of `CaseHom.fst` and `CaseHom.snd`, are
terminal, a coproduct and a product, relative to every type, N and every type with N in it
included: the owner's `preservation_holds` at N's sort oracle, code and values, with pairings on
the classes from `HMGU`. Proved in `M_c^N` from its own constructions, not from full
faithfulness. -/
theorem arrowQuotientUniversal_preservationNat (hMGU : HMGU) :
    (natCaseArrowCategory hMGU).IsTerminal (fun _ => True) (liftGenSort natSignature .one) ∧
      (∀ B C : CaseSort genSignature.Base,
        (natCaseArrowCategory hMGU).IsCoprod (fun _ => True)
          (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
            (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inl B C))
          (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
            (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inr B C))) ∧
      ∀ B C : CaseSort genSignature.Base,
        (natCaseArrowCategory hMGU).IsProd (fun _ => True)
          (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
            (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.fst B C))
          (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
            (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.snd B C)) :=
  (ArrowQuotientUniversal.preservation_holds natSignature natOracle SortCode.nat natValue
    isValue_natValue (CaseTyped.arrowQuotientLiftArrows_at natSignature)
    (CaseTyped.arrowQuotientLiftEquivC_at natSignature)).2.2.2.2.2
    (ArrowQuotientUniversal.injections_at isValue_genValue)
    (ArrowQuotientUniversal.projections_at isValue_genValue)
    (ArrowQuotientUniversal.pairingClasses_of_pairings
      (ArrowQuotientUniversal.pairings_at hMGU natOracle SortCode.nat isValue_natValue))
    (arrowQuotientIdentity_at isValue_natValue) (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue)
    (arrowQuotientClassLaws_at _ _ _ _
      (arrowQuotientUnits_at natOracle SortCode.nat isValue_natValue)
      (arrowQuotientAssoc_at natOracle SortCode.nat isValue_natValue))

/-- **Against N itself as a test object** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire,
L.hMGU and S3.N): `arrowQuotientUniversal_preservationNat` at the test object `N`: N has exactly
one class into the lift of `1`; every two classes from the lifts of `B` and `C` into N factor
through the images of the injections, uniquely; every two classes from N into the lifts of `B` and
`C` factor through the images of the projections, uniquely. N is outside the embedding's image, so
full faithfulness says nothing here. -/
theorem arrowQuotientUniversal_preservationAtNat (hMGU : HMGU) (B C : CaseSort genSignature.Base) :
    (∃ t : (natCaseArrowCategory hMGU).Hom sortNat (liftGenSort natSignature .one),
        ∀ t', t' = t) ∧
      (∀ (p : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature B) sortNat)
          (q : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature C) sortNat),
        ∃ h : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature (.sum B C)) sortNat,
          ((natCaseArrowCategory hMGU).comp h
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inl B C)) = p ∧
            (natCaseArrowCategory hMGU).comp h
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inr B C)) = q) ∧
          ∀ h', (natCaseArrowCategory hMGU).comp h'
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inl B C)) = p →
            (natCaseArrowCategory hMGU).comp h'
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.inr B C)) = q →
            h' = h) ∧
      ∀ (p : (natCaseArrowCategory hMGU).Hom sortNat (liftGenSort natSignature B))
        (q : (natCaseArrowCategory hMGU).Hom sortNat (liftGenSort natSignature C)),
        ∃ h : (natCaseArrowCategory hMGU).Hom sortNat (liftGenSort natSignature (.prod B C)),
          ((natCaseArrowCategory hMGU).comp
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.fst B C)) h = p ∧
            (natCaseArrowCategory hMGU).comp
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.snd B C)) h = q) ∧
          ∀ h', (natCaseArrowCategory hMGU).comp
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.fst B C)) h' = p →
            (natCaseArrowCategory hMGU).comp
              (arrowQuotientLift (CaseTyped.arrowQuotientLiftArrows_at natSignature)
                (CaseTyped.arrowQuotientLiftEquivC_at natSignature) (CaseHom.snd B C)) h' = q →
            h' = h :=
  have h := arrowQuotientUniversal_preservationNat hMGU
  ⟨h.1.2 sortNat trivial, h.2.1 B C sortNat trivial, h.2.2 B C sortNat trivial⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
