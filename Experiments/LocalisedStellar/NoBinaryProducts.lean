import Experiments.LocalisedStellar.GNetStarPolycategory

/-!
# The localised stellar model: no self-products in the sign-tested sector (Q's Theorem 1)

**Q's Theorem 1** (`not_injective_pairing_testObject`). Write `S(A, B)` for the arrows `A → B` of
the sign-tested sector up to `~E` (`SHom A B`). Let `A` and `P` be formulas with arrows both ways,
fix an atom `X`, and let `Γ_N = X^{⊗N} ⊗ (X^{⊗N} ⊸ A)`, with `B ⊸ C = B^⊥ ⅋ C`
(`testObject x A n`, for `N = n + 1`). Then for all large `N` no map
`S(Γ_N, A) × S(Γ_N, A) → S(Γ_N, P)` is injective: there are at least `N!` arrows `Γ_N → A` and at
most `(N + m)!` arrows `Γ_N → P`, with `m = pos(A) + neg(P)`, and `(N + m)! < N!²` for all large
`N`. So no formula `P` is a product `A × A` in the sector (`no_binary_product`), and the sector has
no binary products as a category: there is not even
a family of surjections `S(B, P) → S(B, A) × S(B, A)`, one for every `B`, natural or not
(`no_surjective_pairing`), so no weak product `A × A` either: a weak product makes the pairing
induced by its projections surjective at every stage, and asks no uniqueness. And no formula
represents `S(−, X) × S(−, X)` (`not_representable_sq`, Q's atom formulation); by
`no_surjective_pairing` the same holds for `S(−, A) × S(−, A)` with any formula `A`. All of these
are about self-products: products `A × B` with `A ≠ B` are not excluded here.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The sector.** `SHom A B` is the model's `NetE [A.dual, B]`
(`LocalisedStellar.GNetStarPolycategory`): the G-nets on the root placement of `⊢ A^⊥, B`, two
being equal when their stars are `~E` (`gnetSetoid`). By the representation theorem
(`gnet_represents`, `LocalisedStellar.GNets`) they are the sign-tested arrows over that placement
up to `~E`. The objects are the MLL formulas without units, and every atom and every formula is
allowed. `SHom` is a type of arrows: no category structure is used here, and composition appears
only where a statement needs it, as the model's `netCompE`, the wired cut (`sComp`).

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses. `factorial` is the main library's `PermutationCount.factorial`. `charge A`, the
`c(A)` above, is the number of tensors of `A` less its number of pars; `posCount A` and
`negCount A`, `pos(A)` and `neg(A)`, are its numbers of positive and of negative leaves.
- `not_injective_pairing_testObject`, Q's Theorem 1. Hypotheses: `x : Nat`, the index of the atom
  `X`; `hAP : Nonempty (SHom A P)` and `hPA : Nonempty (SHom P A)`, for any formulas `A` and `P`.
  Conclusion: some `n₀` such that for every `n ≥ n₀` no
  `f : SHom (testObject x A n) A × SHom (testObject x A n) A → SHom (testObject x A n) P` is
  injective. The threshold is existential.
- `testObject_counts`, its counts. Hypotheses: `x : Nat`, `hc : charge P = charge A` and `n : Nat`.
  Conclusion: an injection `Fin (factorial (n + 1)) → SHom (testObject x A n) A`; an injection
  `SHom (testObject x A n) P → Fin (factorial (n + 1 + (posCount A + negCount P)))`; and some `N₀`
  with `factorial (N + (posCount A + negCount P)) < factorial N * factorial N` for every
  `N ≥ N₀`. The two injections are also stated alone: `sHom_testObject_lowerBound`, with no
  hypothesis, and `sHom_testObject_upperBound`, with `hc`.
- `netE_upperBound`, the upper bound on every sequent of degree `0`. Hypothesis:
  `hd : listDefect Γ = 0`, for any list of formulas `Γ`. Conclusion: an injection
  `NetE Γ → Fin (factorial (negLeaves Γ).length)`.

**The fixtures**, kept beside the theorem that bounds them, as the model keeps its counterexamples.
Each refutes one construction, in the sign-tested sector up to `~E`, and nothing outside it.
- `not_injective_pairing_testObject` itself refutes, for formulas `A` and `P` with arrows both
  ways, every injective map `S(Γ_N, A) × S(Γ_N, A) → S(Γ_N, P)` at the test objects, for all large
  `N`: any map, not only a pairing with projections, with no naturality and no composition.
- `no_surjective_pairing (A P : Formula)`: no family of surjections
  `SHom B P → SHom B A × SHom B A`, one for every formula `B`, whatever the maps. It takes no other
  hypothesis: the arrows both ways come from the surjections at `B = A` and at `B = P`.
- `no_binary_product (hMGU) (A : Formula)`: no formula `P` with `π₁ π₂ : SHom P A` such that, for
  every formula `B`, `f ↦ (sComp hMGU f π₁, sComp hMGU f π₂)` is injective and surjective from
  `SHom B P` to `SHom B A × SHom B A`. This is the product of `A` with itself, with the model's
  composition; products `A × B` with `A ≠ B` are not covered. `hMGU` is taken only because `sComp`
  needs it to be defined; the proof uses only the surjectivity, through `no_surjective_pairing`.
- `not_representable_sq (i : Nat)`: no formula `P` has, for every formula `B`, a bijection
  `SHom B P → SHom B (.atom i) × SHom B (.atom i)`. No naturality is asked, so this is stronger than
  saying that no object represents `S(−, Xᵢ) × S(−, Xᵢ)`.

**The proof**, agent Q's, in five steps, all static, as Q said: no composition and no `hMGU`.
1. **Degree.** The arrows `A → B` lie on `⊢ A^⊥, B`, of degree `c(A) − c(B)` (`listDefect_hom`).
   The degree of a sign-tested arrow is not negative (the model's `IsSignTestedArrow.degree_nonneg`,
   from `defect_nonneg`), so `c(B) ≤ c(A)` (`charge_le_of_sHom`), and arrows both ways give
   `c(P) = c(A)` (`charge_eq_of_sHom`).
2. **Degree `0`.** `c(Γ_N) = c(A)` (`charge_testObject`), so the arrows `Γ_N → A` and `Γ_N → P`
   lie on sequents of degree `0` (`listDefect_testObject`).
3. **The lower bound** (`sHom_testObject_lowerBound`). Take a permutation `us` of the `N` leaves
   of `(X^{⊗N})^⊥` in `Γ_N^⊥`. Its evaluation linking (`evalLinking`) links the `i`-th `X` of the
   `X^{⊗N}` in `Γ_N^⊥` to `us[i]`, and `A^⊥` to `A` by the η-expanded identity. It is the linking
   of a MIX-free derivation (`realizable_evalLinking`, with `Realizable`), so it is correct
   (`isCorrectLinking_of_derivation`), and its vehicle is an arrow (`linkNet`). Two permutations
   give one arrow only if they are equal (`evalLinking_inj`, `linkEquiv_of_linkNet`, through the
   model's `vehicle_plainSiteEquivalent_iff`). The `N!` permutations (`PermutationCount.allPerms`)
   give `N!` distinct arrows.
4. **The upper bound** (`netE_upperBound`, `sHom_testObject_upperBound`). On a sequent of degree
   `0`, a G-net is `~E` to the vehicle of a correct linking (`exists_linking_of_degree_zero`,
   through the model's `isSignTestedArrow_degree_zero_iff` and `exists_correctLinking`). A linking
   that joins duals is determined, up to the orientation and order of its pairs, by the partners of
   its positive leaves (`positivePartners`, `linkEquiv_of_enc`), and these are a permutation of its
   negative leaves (`enc_perm`). `⊢ Γ_N^⊥, P` has `N + pos(A) + neg(P)` negative leaves
   (`length_negLeaves_testObject`).
5. **The comparison.** `(N + m)! < N!²` for all large `N`
   (`PermutationCount.exists_factorial_add_lt_sq`), and no map from the pairs into a smaller set is
   injective (`PermutationCount.not_injective_sq`). These two counting facts are classical and
   elementary. What is new is the theorem about this sector, Q's, and its formalisation.

**Where the formal proof differs from Q's hand proof.**
- The upper bound is coarser: `(N + m)!`, with `m = pos(A) + neg(P)` over all atoms together, where
  Q's is atom by atom, `K·(N + m_X)!`. The coarser bound suffices for step 5.
- The evaluation linkings are correct because they are linkings of MIX-free derivations
  (sequentialisable, hence correct), where Q checks the tree condition by hand.
- Degree `0` is read through `isSignTestedArrow_degree_zero_iff` and `exists_correctLinking`, which
  are static, not through `linkingToErased_bijective`, which takes `hMGU`.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. Here: the sign-tested sector, whose arrows are the G-nets up to `~E`; MLL without
units; every atom and every formula. Everything is static except `no_binary_product`, which takes
`hMGU` only for the composition `sComp`. Both take it as their first explicit argument.

**What is not claimed.**
- Anything outside the sign-tested sector up to `~E`. In particular nothing about R00's admissible
  arrows that are not sign-tested: Q's record excludes that sector, whose arrows can have degree
  `−1`, so that step 1 fails there. Nothing here bears on Fox's theorem either (`Cotensor.fox`,
  `LocalisedStellar.FoxTheorem`), by which `A ⅋ B` is a product of `A` and `B` in the category `C`
  of commutative `⅋`-comonoids and comonoid morphisms of a `∗`-polycategory with a cotensor; its
  reading in R00, with the cotensor of the admissible arrows, is in
  `LocalisedStellar.AdmissibleCotensor` (E6).
- Products `A × B` with `A ≠ B`, weak or not, and products in subcategories. Weak self-products
  are excluded, by `no_surjective_pairing` (above); the statements quantify over every formula `B`
  or use the test objects. Q's record studies subcategories by hand
  and by computation; none of that is formalised here.
- Q's bound: the upper bound here is coarser, as above.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: Q's Theorem 1 is new mathematics from #58's research.

**The public surface**, as the promotion's map keeps it: 78 declarations, with `posCount_dual`,
which review 33's re-audit keeps beside the model's `parCount_dual`.
- The headlines and fixtures above: `not_injective_pairing_testObject`, `testObject_counts`,
  `sHom_testObject_lowerBound`, `sHom_testObject_upperBound`, `netE_upperBound`,
  `no_surjective_pairing`, `no_binary_product` and `not_representable_sq`.
- The definitions they are stated with: `SHom`, `sComp`, `charge`, `tensorPow`, `testObject`,
  `posCount`, `negCount` and `negLeaves`.
- The degree: `charge_dual`, `charge_tensor`, `charge_par`, `charge_tensorPow`, `listDefect_hom`,
  `charge_le_of_sHom`, `charge_eq_of_sHom`, `sHom_self_nonempty` (the identity is an arrow),
  `charge_testObject`, `listDefect_testObject` and `dual_testObject`.
- The linkings of MIX-free derivations: `Realizable`, `Realizable.perm`, `realizable_ax`,
  `Realizable.par`, `Realizable.tensor`, `realizable_eta` and `Realizable.isCorrectLinking`.
- The lower bound: `powLeaves`, `length_powLeaves`, `powLeaves_ext`, `nodup_powLeaves`,
  `map_fst_negs`, `realizable_tensorPow`, `realizable_parPow`, `evalLinking`,
  `realizable_evalLinking`, `eq_of_common_end`, `mem_of_linkEquiv`, `nodup_ends_of_isLinking`,
  `evalLinking_inj`, `linkNet`, `linkNet_erasedEquivalent` and `linkEquiv_of_linkNet`.
- The upper bound: `sgnAt`, `sequentLeafSign`, `posLeaves`, `leafSign_of_isVertex`,
  `signs_of_joinsDual`, `orientPos`, `orientPos_signs`, `partner`, `partner_eq`,
  `positivePartners`, `canonLinking`, `flatMap_ends_perm`, `flatMap_ends_orient`,
  `reorient_orientPos`, `map_fst_orientPos_perm`, `map_snd_orientPos_perm`,
  `nodup_map_fst_orientPos`, `enc_perm`, `linkEquiv_canon`, `linkEquiv_of_enc`,
  `exists_linking_of_degree_zero`, `negCount_dual`, `posCount_dual`, `length_filter_routes`,
  `length_negLeaves_pair`, `posCount_tensorPow`, `negCount_tensorPow` and
  `length_negLeaves_testObject`.

One declaration is private: `realizable_perm_aux`, the induction behind `Realizable.perm`.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model:
review 32 placed Q's Theorem 1 there, with the R00 semantics. Its counting is the main library's
`PermutationCount`. Several of its lemmas are generic facts about linkings, derivations or formulas,
whose natural owners are elsewhere; they stay here, as the promotion's map places them.

**The records** (#58). Q's Theorem 1 is agent Q's, by hand (issuecomment-7223741982, §1). Agent L3
proved it in Lean, with the corollaries (a) and (b), in phase 1 of review 29's third priority
(issuecomment-7227273746); phase 2 (issuecomment-7228250117) records it as proved in full, at
3af604e. Review 32 (issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** 79 of the 82 declarations of the probe
`Probe/ProductObstruction.lean` of branch `research/c3-r00-obstructions` at 3af604e (blob c1502e9,
unchanged since its one commit, c445dbc), with their statements and proofs unchanged but for these:
- the names: the probe's namespace `MLL.R00Obstructions` is the model's, `MLL.LocalisedStellar`;
  `theorem1` and `theorem1_counts` are `not_injective_pairing_testObject` and `testObject_counts`;
  and `canon`, `enc` and `leafSign` are `canonLinking`, `positivePartners` and `sequentLeafSign`,
  as the promotion's map renames them;
- the counting is the main library's `PermutationCount`, whose `factorial` and
  `exists_factorial_add_lt_sq` are the probe's `fact` and `exists_fact_add_lt_sq`;
- three declarations are not ported, each restating a library declaration: `parCount_dual`, for the
  model's `parCount_dual` (`LocalisedStellar.MemberCount`), as the map plans; and, found by a
  comparison of type hashes with the main branch, `mem_of_reorient`, for the main library's
  `Reorient.mem_of_left` (`DerivationConnectedness`; the same statement and binders), and
  `isPosAtom`, for the main library's `Formula.IsPositiveAtom` (`LocatedOneClassOrientation`; the
  same definition, `true` exactly at an atom `Xᵢ`). So `leafSign_of_isVertex` states
  `C.IsPositiveAtom` where the probe has `isPosAtom C`, and the proofs of `mem_of_linkEquiv` and
  `signs_of_joinsDual` name the main library's declarations;
- the docstrings: the model's lemmas, which the probe cited as the main branch's, are cited as the
  model's; several docstrings are made exact against their binders; those of `posLeaves` and
  `posCount`, which described two definitions each, are split, so that `negLeaves` and `negCount`
  have their own; and the labels (a) and (b) are named as Q's;
- three lines are rewrapped. The module header is new.

**Imports.** The module imports `LocalisedStellar.GNetStarPolycategory`, which owns the sector
(`NetE`, `gnetSetoid`, `GNet.over`) and its composition (`netCompE`). Every other module that owns
a declaration the proofs use is in its import closure, so the build needs no other import: in the
model, `GNets` (`GNet`, `GNet.ident`, `GNet.ofSignTested`), `GradedStarPolycategory` (the degree),
`ErasedArrowClasses`, `CorrectLinkings` (correct linkings and their vehicles), `DefinableArrows`,
`DefinabilityBehaviour`, `ErasureCongruence` (`~E`), `PlainSiteEquivalence`, `DefectGrading`
(`listDefect`), `SignTestedCut` and `MemberCount` (the counts of a formula) and `Representation`
(`vehicle`); in the main library, `PermutationCount` (through `ProofLikeStructure`, which imports
it), `ProofTranslation`, `Sequentialisation` and `DerivationConnectedness` (`LinkEquiv`, `Reorient`,
MIX-freeness and the η-expansion), `LocatedSoundness` (derivations, their links and placements),
`ProofLikeStructure` (linkings and leaves), `LocatedOneClassOrientation`
(`Formula.IsPositiveAtom`), `FinitePrincipalMGUExistence` (the statement `hMGU` assumes), and the
formulas, sequent vertices and constellations below them. The probe also imported
`Probe.PermutationCount` and `TranscendentalSyntax.ProofTranslation`; the main library's
`PermutationCount` and `ProofTranslation` are both in that closure.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure
open PermutationCount (factorial allPerms mem_allPerms length_allPerms nodup_allPerms
  exists_injective_of_nodup exists_injective_fin_of_mem exists_factorial_add_lt_sq not_injective_sq)

/-! ## Step 1: the degree -/

section Degree

/-- **The charge** `c(A) = t(A) − p(A)`: tensors less pars. -/
def charge (A : Formula) : Int := (tensorCount A : Int) - (parCount A : Int)

theorem charge_dual (A : Formula) : charge A.dual = - charge A := by
  simp only [charge, tensorCount_dual, parCount_dual]
  omega

/-- **The degree of the arrows `A → B`**, that of the sequent `⊢ A^⊥, B` (`listDefect`), is
`c(A) − c(B)`. -/
theorem listDefect_hom (A B : Formula) : listDefect [A.dual, B] = charge A - charge B := by
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_add_parCount B
  have e₃ := tensorCount_dual A
  have e₄ := leafCount_dual A
  simp only [listDefect, charge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The sign-tested hom-set** `S(A, B)`: the G-nets on the root placement of `⊢ A^⊥, B`, up to
`~E` (the model's `NetE`). By the representation theorem (`gnet_represents`), these are the
sign-tested arrows over that placement up to `~E`. -/
abbrev SHom (A B : Formula) : Type := NetE [A.dual, B]

/-- **An arrow `A → B` makes `c(B) ≤ c(A)`**: its degree is not negative (the model's
`IsSignTestedArrow.degree_nonneg`, from `defect_nonneg`). -/
theorem charge_le_of_sHom {A B : Formula} (h : Nonempty (SHom A B)) : charge B ≤ charge A := by
  obtain ⟨q⟩ := h
  obtain ⟨N, -⟩ := Quotient.exists_rep q
  have h₀ := (GNet.over N).degree_nonneg
  rw [degree_rootPlacement, listDefect_hom] at h₀
  omega

/-- **Step 1: arrows both ways force equal charges.** -/
theorem charge_eq_of_sHom {A P : Formula} (hAP : Nonempty (SHom A P))
    (hPA : Nonempty (SHom P A)) : charge P = charge A := by
  have h₁ := charge_le_of_sHom hAP
  have h₂ := charge_le_of_sHom hPA
  omega

/-- **The identity is an arrow**: `GNet.ident`, read over `⊢ A^⊥, A`. -/
theorem sHom_self_nonempty (A : Formula) : Nonempty (SHom A A) := by
  have N := GNet.ident A.dual
  rw [Formula.dual_dual] at N
  exact ⟨Quotient.mk _ N⟩

end Degree

/-! ## Step 2: the test objects -/

section TestObjects

/-- **`X^{⊗(n+1)}`**, right-nested: `X ⊗ (X ⊗ (⋯ ⊗ X))`. -/
def tensorPow (x : Nat) : Nat → Formula
  | 0 => .atom x
  | n + 1 => .tensor (.atom x) (tensorPow x n)

/-- **Q's test object** `Γ_{n+1} = X^{⊗(n+1)} ⊗ (X^{⊗(n+1)} ⊸ A)`, with `B ⊸ C = B^⊥ ⅋ C`. -/
def testObject (x : Nat) (A : Formula) (n : Nat) : Formula :=
  .tensor (tensorPow x n) (.par (tensorPow x n).dual A)

theorem charge_tensorPow (x : Nat) : ∀ n, charge (tensorPow x n) = n
  | 0 => rfl
  | n + 1 => by
      have ih := charge_tensorPow x n
      simp only [charge, tensorPow, tensorCount, parCount] at ih ⊢
      omega

theorem charge_tensor (a b : Formula) : charge (.tensor a b) = charge a + charge b + 1 := by
  simp only [charge, tensorCount, parCount]
  omega

theorem charge_par (a b : Formula) : charge (.par a b) = charge a + charge b - 1 := by
  simp only [charge, tensorCount, parCount]
  omega

/-- **`c(Γ_N) = c(A)`.** -/
theorem charge_testObject (x : Nat) (A : Formula) (n : Nat) :
    charge (testObject x A n) = charge A := by
  rw [testObject, charge_tensor, charge_par, charge_dual, charge_tensorPow]
  omega

/-- **Step 2: the arrows `Γ_N → B` have degree `0`** when `c(B) = c(A)`. -/
theorem listDefect_testObject (x : Nat) (A : Formula) (n : Nat) {B : Formula}
    (h : charge B = charge A) : listDefect [(testObject x A n).dual, B] = 0 := by
  rw [listDefect_hom, charge_testObject, h]
  omega

theorem dual_testObject (x : Nat) (A : Formula) (n : Nat) :
    (testObject x A n).dual = .par (tensorPow x n).dual (.tensor (tensorPow x n) A.dual) := by
  simp only [testObject, Formula.dual, Formula.dual_dual]

end TestObjects

/-! ## Linkings realised by MIX-free derivations -/

section Realised

/-- **A linking realised by a MIX-free derivation**, at a placement of its conclusions. -/
def Realizable (Γ : List Formula) (Θ : Placement) (L : Links) : Prop :=
  ∃ d : Derivation Γ, d.MixFree ∧ d.links Θ = L

/-- The main library's `Derivation.exists_links_perm` (`Sequentialisation`), keeping
MIX-freeness. -/
private theorem realizable_perm_aux {Θ Θ' : Placement} (hp : Θ.Perm Θ') :
    ∀ (P : Placement) {Γ' : List Formula} (d : Derivation Γ'), d.MixFree →
      (P ++ Θ').map Prod.fst = Γ' → ∀ {Γ : List Formula}, (P ++ Θ).map Prod.fst = Γ →
        ∃ d' : Derivation Γ, d'.MixFree ∧ d'.links (P ++ Θ) = d.links (P ++ Θ') := by
  induction hp with
  | nil =>
      intro P Γ' d hd hΓ' Γ hΓ
      subst hΓ' hΓ
      exact ⟨d, hd, rfl⟩
  | cons x _ ih =>
      intro P Γ' d hd hΓ' Γ hΓ
      have := ih (P ++ [x]) d hd (by simpa using hΓ') (Γ := Γ) (by simpa using hΓ)
      simpa using this
  | swap x y l =>
      intro P Γ' d hd hΓ' Γ hΓ
      have e₁ : Γ' = P.map Prod.fst ++ x.1 :: y.1 :: l.map Prod.fst := by rw [← hΓ']; simp
      have e₂ : Γ = P.map Prod.fst ++ y.1 :: x.1 :: l.map Prod.fst := by rw [← hΓ]; simp
      subst e₁ e₂
      refine ⟨.exch (P.map Prod.fst) d, hd, ?_⟩
      show d.links (swapAt (P.map Prod.fst).length (P ++ y :: x :: l)) = _
      rw [List.length_map, swapAt_append]
  | trans _ _ ih₁ ih₂ =>
      intro P Γ' d hd hΓ' Γ hΓ
      obtain ⟨d₁, hd₁, h₁⟩ := ih₂ P d hd hΓ' rfl
      obtain ⟨d₂, hd₂, h₂⟩ := ih₁ P d₁ hd₁ rfl hΓ
      exact ⟨d₂, hd₂, h₂.trans h₁⟩

/-- **Exchange**: a permuted placement, the formulas moving with their addresses. -/
theorem Realizable.perm {Γ Γ' : List Formula} {Θ Θ' : Placement} {L : Links}
    (h : Realizable Γ' Θ' L) (hp : Θ.Perm Θ') (hΓ : Θ.map Prod.fst = Γ)
    (hΓ' : Θ'.map Prod.fst = Γ') : Realizable Γ Θ L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact realizable_perm_aux hp [] d hd hΓ' hΓ

theorem realizable_ax (i : Nat) (u v : SequentVertex) :
    Realizable [.atom i, .negAtom i] [(.atom i, u), (.negAtom i, v)] [(u, v)] :=
  ⟨.ax i, trivial, rfl⟩

theorem Realizable.par {A B C : Formula} {Γ : List Formula} {w : SequentVertex} {Θ : Placement}
    {L : Links} (h : Realizable (A :: B :: Γ) ((A, child w .left) :: (B, child w .right) :: Θ) L) :
    Realizable (.par A B :: Γ) ((C, w) :: Θ) L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨.par d, hd, rfl⟩

theorem Realizable.tensor {A B C : Formula} {Γ Δ : List Formula} {w : SequentVertex}
    {Θ₁ Θ₂ : Placement} {L₁ L₂ : Links} (h₁ : Realizable (A :: Γ) ((A, child w .left) :: Θ₁) L₁)
    (h₂ : Realizable (B :: Δ) ((B, child w .right) :: Θ₂) L₂) (hl : Θ₁.length = Γ.length) :
    Realizable (.tensor A B :: (Γ ++ Δ)) ((C, w) :: (Θ₁ ++ Θ₂)) (L₁ ++ L₂) := by
  obtain ⟨d, hd, rfl⟩ := h₁
  obtain ⟨e, he, rfl⟩ := h₂
  refine ⟨.tensor d e, ⟨hd, he⟩, ?_⟩
  show d.links ((A, child w .left) :: (Θ₁ ++ Θ₂).take Γ.length) ++
      e.links ((B, child w .right) :: (Θ₁ ++ Θ₂).drop Γ.length) = _
  rw [List.take_left' hl, List.drop_left' hl]

theorem realizable_eta (C : Formula) (v v' : SequentVertex) :
    Realizable [C, C.dual] [(C, v), (C.dual, v')]
      ((Derivation.etaExpansion C).links [(C, v), (C.dual, v')]) :=
  ⟨_, Derivation.etaExpansion_mixFree C, rfl⟩

/-- **A linking realised at the root placement is correct**: it is the linking of a MIX-free
derivation (the model's `isCorrectLinking_of_derivation`). -/
theorem Realizable.isCorrectLinking {Γ : List Formula} {L : Links}
    (h : Realizable Γ (rootPlacement Γ 0) L) : IsCorrectLinking Γ L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact isCorrectLinking_of_derivation d hd d.isLinking (LinkEquiv.refl _)

end Realised

/-! ## Step 3: the lower bound, `N!` evaluations -/

section Lower

/-- **The leaves of `tensorPow x n` at `w`**, left to right; those of its dual are at the same
addresses. -/
def powLeaves : Nat → SequentVertex → List SequentVertex
  | 0, w => [w]
  | n + 1, w => child w .left :: powLeaves n (child w .right)

theorem length_powLeaves : ∀ (n : Nat) (w : SequentVertex), (powLeaves n w).length = n + 1
  | 0, _ => rfl
  | n + 1, w => by simp [powLeaves, length_powLeaves n (child w .right)]

theorem powLeaves_ext : ∀ (n : Nat) (w : SequentVertex), ∀ y ∈ powLeaves n w,
    y.1 = w.1 ∧ ∃ ρ : List Branch, y.2 = w.2 ++ ρ
  | 0, w, y, h => by
      rw [powLeaves, List.mem_singleton] at h
      subst h
      exact ⟨rfl, [], by simp⟩
  | n + 1, w, y, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, [.left], rfl⟩
      · obtain ⟨e₁, ρ, e₂⟩ := powLeaves_ext n (child w .right) y h
        exact ⟨e₁, .right :: ρ, by rw [e₂]; simp [child]⟩

theorem nodup_powLeaves : ∀ (n : Nat) (w : SequentVertex), (powLeaves n w).Nodup
  | 0, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n + 1, w => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_powLeaves n _⟩
      obtain ⟨-, ρ, e⟩ := powLeaves_ext n (child w .right) _ h
      simp only [child, List.append_assoc, List.singleton_append] at e
      have := List.append_cancel_left e
      simp at this

theorem map_fst_negs (x : Nat) (us : List SequentVertex) :
    (us.map fun u => ((Formula.negAtom x), u)).map Prod.fst =
      List.replicate us.length (.negAtom x) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]

/-- **The tensored `X`'s against `X^⊥`'s at any addresses `us`**: the `i`-th leaf of
`X^{⊗(n+1)}` linked to `us[i]`. -/
theorem realizable_tensorPow (x : Nat) : ∀ (n : Nat) (w : SequentVertex)
    (us : List SequentVertex), us.length = n + 1 →
      Realizable (tensorPow x n :: List.replicate (n + 1) (.negAtom x))
        ((tensorPow x n, w) :: us.map fun u => (.negAtom x, u)) ((powLeaves n w).zip us)
  | 0, w, [u], _ => realizable_ax x w u
  | n + 1, w, u :: us, h =>
      Realizable.tensor (C := tensorPow x (n + 1)) (w := w) (realizable_ax x (child w .left) u)
        (realizable_tensorPow x n (child w .right) us (by simpa using h)) rfl
  | 0, _, [], h => absurd h (by simp)
  | 0, _, _ :: _ :: _, h => absurd h (by simp)
  | _ + 1, _, [], h => absurd h (by simp)

/-- **The `X^⊥`'s parred into `(X^{⊗(n+1)})^⊥`**, at their leaves' addresses. -/
theorem realizable_parPow (x : Nat) : ∀ (n : Nat) (w : SequentVertex) (R : List Formula)
    (Θ : Placement) (L : Links), Θ.map Prod.fst = R →
      Realizable (List.replicate (n + 1) (.negAtom x) ++ R)
        ((powLeaves n w).map (fun u => (.negAtom x, u)) ++ Θ) L →
      Realizable ((tensorPow x n).dual :: R) (((tensorPow x n).dual, w) :: Θ) L
  | 0, _, _, _, _, _, h => h
  | n + 1, w, R, Θ, L, hΘ, h => by
      have h₁ : Realizable (List.replicate (n + 1) (.negAtom x) ++ (R ++ [.negAtom x]))
          ((powLeaves n (child w .right)).map (fun u => (.negAtom x, u)) ++
            (Θ ++ [(.negAtom x, child w .left)])) L := by
        refine h.perm ?_ ?_ ?_
        · rw [← List.append_assoc]
          exact List.perm_append_singleton _ _
        · simp only [List.map_append, map_fst_negs, length_powLeaves, hΘ, List.map_cons,
            List.map_nil]
        · simp only [List.map_append, map_fst_negs, length_powLeaves, hΘ, powLeaves,
            List.map_cons, List.replicate_succ, List.cons_append]
      have h₂ := realizable_parPow x n (child w .right) (R ++ [.negAtom x])
        (Θ ++ [(.negAtom x, child w .left)]) L (by simp [hΘ]) h₁
      refine Realizable.par (h₂.perm ?_ ?_ ?_)
      · exact (List.Perm.swap _ _ _).trans ((List.perm_append_singleton _ _).symm.cons _)
      · simp [hΘ]
      · simp [hΘ]

/-- **The evaluation linking `λ_us`** of `⊢ Γ_{n+1}^⊥, A`: the `i`-th `X` of the `X^{⊗(n+1)}`
inside `Γ_{n+1}^⊥` linked to `us[i]`, an `X^⊥` of `(X^{⊗(n+1)})^⊥`, and `A^⊥` linked to `A` by
the η-expanded identity. -/
def evalLinking (A : Formula) (n : Nat) (us : List SequentVertex) : Links :=
  (powLeaves n (0, [.right, .left])).zip us ++
    (Derivation.etaExpansion A).links [(A, (1, [])), (A.dual, (0, [.right, .right]))]

/-- **Each permutation of the `X^⊥` leaves gives a linking realised by a MIX-free derivation**,
so a correct one (`Realizable.isCorrectLinking`): the evaluation precomposed with the
permutation. -/
theorem realizable_evalLinking (x : Nat) (A : Formula) (n : Nat) {us : List SequentVertex}
    (hus : us.Perm (powLeaves n (0, [.left]))) :
    Realizable [(testObject x A n).dual, A] (rootPlacement [(testObject x A n).dual, A] 0)
      (evalLinking A n us) := by
  have hl : us.length = n + 1 := by rw [hus.length_eq, length_powLeaves]
  rw [dual_testObject]
  show Realizable _ [(_, (0, [])), (A, (1, []))] _
  refine Realizable.par ?_
  refine realizable_parPow x n (0, [.left]) [.tensor (tensorPow x n) A.dual, A]
    [(.tensor (tensorPow x n) A.dual, (0, [.right])), (A, (1, []))] _ rfl ?_
  have h₅ : Realizable
      (.tensor (tensorPow x n) A.dual :: (List.replicate (n + 1) (.negAtom x) ++ [A]))
      ((.tensor (tensorPow x n) A.dual, (0, [.right])) ::
        ((us.map fun u => (.negAtom x, u)) ++ [(A, (1, []))])) (evalLinking A n us) :=
    Realizable.tensor (realizable_tensorPow x n (0, [.right, .left]) us hl)
      ((realizable_eta A (1, []) (0, [.right, .right])).perm (List.Perm.swap _ _ _) rfl rfl)
      (by rw [List.length_map, hl, List.length_replicate])
  have h₄ : Realizable (List.replicate (n + 1) (.negAtom x) ++ [.tensor (tensorPow x n) A.dual, A])
      ((us.map fun u => (.negAtom x, u)) ++
        [(.tensor (tensorPow x n) A.dual, (0, [.right])), (A, (1, []))]) (evalLinking A n us) :=
    h₅.perm List.perm_middle
      (by simp only [List.map_append, map_fst_negs, hl, List.map_cons, List.map_nil])
      (by simp only [List.map_cons, List.map_append, map_fst_negs, hl, List.map_nil])
  exact h₄.perm (((hus.map _).symm).append_right _)
    (by simp only [List.map_append, map_fst_negs, length_powLeaves, List.map_cons, List.map_nil])
    (by simp only [List.map_append, map_fst_negs, hl, List.map_cons, List.map_nil])

/-- **Two pairs with a common end are one pair**, in a list of pairs whose ends do not repeat, as
in a linking (`nodup_ends_of_isLinking`). -/
theorem eq_of_common_end : ∀ {L : Links}, (L.flatMap fun e => [e.1, e.2]).Nodup →
    ∀ {p q : SequentVertex × SequentVertex}, p ∈ L → q ∈ L → ∀ {y : SequentVertex},
      (y = p.1 ∨ y = p.2) → (y = q.1 ∨ y = q.2) → p = q
  | [], _, _, _, hp, _, _, _, _ => absurd hp List.not_mem_nil
  | e :: L, h, p, q, hp, hq, y, hyp, hyq => by
      rw [List.flatMap_cons] at h
      obtain ⟨hn₁, hn₂, hn₃⟩ := List.nodup_append.mp h
      have hends : ∀ r ∈ L, ∀ {z}, (z = r.1 ∨ z = r.2) →
          z ∈ L.flatMap fun e => [e.1, e.2] := fun r hr z hz =>
        List.mem_flatMap.mpr ⟨r, hr, by rcases hz with rfl | rfl <;> simp⟩
      have hout : ∀ {z}, (z = e.1 ∨ z = e.2) → z ∉ L.flatMap fun e => [e.1, e.2] :=
        fun hz hm => hn₃ _ (by rcases hz with rfl | rfl <;> simp) _ hm rfl
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (hends q hq' hyq) (hout hyp)
      · exact absurd (hends p hp' hyp) (hout hyq)
      · exact eq_of_common_end hn₂ hp' hq' hyp hyq

theorem mem_of_linkEquiv {L L' : Links} (h : LinkEquiv L L') {e : SequentVertex × SequentVertex}
    (he : e ∈ L) : e ∈ L' ∨ (e.2, e.1) ∈ L' := by
  obtain ⟨L₀, hr, hp⟩ := h
  rcases Reorient.mem_of_left hr he with h | h
  · exact .inl (hp.subset h)
  · exact .inr (hp.subset h)

theorem nodup_ends_of_isLinking {Γ : List Formula} {L : Links} (h : IsLinking Γ L) :
    (L.flatMap fun e => [e.1, e.2]).Nodup :=
  (List.Perm.nodup_iff h).mpr (leafVertices_nodup Γ 0)

/-- **Two permutations give the same linking only if they are equal**, the linkings being
compared up to the orientation and order of their pairs (`LinkEquiv`). -/
theorem evalLinking_inj (x : Nat) (A : Formula) (n : Nat) {us us' : List SequentVertex}
    (hus : us.Perm (powLeaves n (0, [.left]))) (hus' : us'.Perm (powLeaves n (0, [.left])))
    (h : LinkEquiv (evalLinking A n us) (evalLinking A n us')) : us = us' := by
  have hl : us.length = n + 1 := by rw [hus.length_eq, length_powLeaves]
  have hl' : us'.length = n + 1 := by rw [hus'.length_eq, length_powLeaves]
  have hc : (powLeaves n (0, [.right, .left])).length = n + 1 := length_powLeaves _ _
  have hnd := nodup_ends_of_isLinking (realizable_evalLinking x A n hus').isCorrectLinking.linking
  refine List.ext_getElem (by rw [hl, hl']) fun i h₁ h₂ => ?_
  have hi : i < (powLeaves n (0, [.right, .left])).length := by omega
  have hz : i < ((powLeaves n (0, [.right, .left])).zip us).length := by
    rw [List.length_zip, hc, hl]; omega
  have hz' : i < ((powLeaves n (0, [.right, .left])).zip us').length := by
    rw [List.length_zip, hc, hl']; omega
  have hp : ((powLeaves n (0, [.right, .left]))[i], us[i]) ∈ evalLinking A n us := by
    refine List.mem_append_left _ ?_
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  have hq : ((powLeaves n (0, [.right, .left]))[i], us'[i]) ∈ evalLinking A n us' := by
    refine List.mem_append_left _ ?_
    have := List.getElem_mem hz'
    rwa [List.getElem_zip] at this
  rcases mem_of_linkEquiv h hp with hp' | hp'
  · have := eq_of_common_end hnd hp' hq (.inl rfl) (.inl rfl)
    exact (Prod.mk.inj this).2
  · have := eq_of_common_end hnd hp' hq (.inr rfl) (.inl rfl)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj this
    exact e₁.trans e₂

/-- **The G-net of a correct linking**: the erased form of its vehicle (`GNet.ofSignTested`),
`~E` to it (`linkNet_erasedEquivalent`). -/
noncomputable def linkNet {Γ : List Formula} {L : Links} (h : IsCorrectLinking Γ L) :
    GNet (rootPlacement Γ 0) :=
  GNet.ofSignTested (rootPlacement_apart Γ 0)
    (isSignTestedArrow_of_definable (vehicle_isDefinableArrow h)).2

theorem linkNet_erasedEquivalent {Γ : List Formula} {L : Links} (h : IsCorrectLinking Γ L) :
    ErasedEquivalent (linkNet h).stars (vehicle Γ L) :=
  GNet.ofSignTested_erasedEquivalent _ _

/-- **Correct linkings give one arrow only when they are one linking**, up to the orientation and
order of their pairs (the model's `vehicle_plainSiteEquivalent_iff`, static). -/
theorem linkEquiv_of_linkNet {Γ : List Formula} {L L' : Links} {h : IsCorrectLinking Γ L}
    {h' : IsCorrectLinking Γ L'}
    (e : Quotient.mk (gnetSetoid Γ) (linkNet h) = Quotient.mk (gnetSetoid Γ) (linkNet h')) :
    LinkEquiv L L' := by
  have e₁ : ErasedEquivalent (linkNet h).stars (linkNet h').stars := Quotient.exact e
  have e₂ : ErasedEquivalent (vehicle Γ L) (vehicle Γ L') :=
    ((linkNet_erasedEquivalent h).symm.trans e₁).trans (linkNet_erasedEquivalent h')
  exact (vehicle_plainSiteEquivalent_iff h h').mp (plainSite_of_erasedEquivalent
    (vehicle_isDefinableArrow h).wires (vehicle_isDefinableArrow h').wires e₂)

/-- **Step 3, the lower bound**: `S(Γ_{n+1}, A)` has at least `(n + 1)!` elements, as an
injection from `Fin (n + 1)!`: the evaluations precomposed with the permutations of the tensored
`X`'s. For every atom `X` and every object `A`. -/
theorem sHom_testObject_lowerBound (x : Nat) (A : Formula) (n : Nat) :
    ∃ f : Fin (factorial (n + 1)) → SHom (testObject x A n) A, Function.Injective f := by
  have hM : (allPerms (powLeaves n (0, [.left]))).length = factorial (n + 1) := by
    rw [length_allPerms, length_powLeaves]
  obtain ⟨g, hg⟩ := exists_injective_of_nodup (nodup_allPerms (nodup_powLeaves n (0, [.left])))
  let idx : Fin (factorial (n + 1)) → Fin (allPerms (powLeaves n (0, [.left]))).length :=
    fun k => ⟨k.val, by rw [hM]; exact k.isLt⟩
  refine ⟨fun k => Quotient.mk _ (linkNet (realizable_evalLinking x A n
      (mem_allPerms.mp (g (idx k)).2)).isCorrectLinking), fun k k' e => ?_⟩
  have h₁ := evalLinking_inj x A n (mem_allPerms.mp (g (idx k)).2)
    (mem_allPerms.mp (g (idx k')).2) (linkEquiv_of_linkNet e)
  have h₂ : idx k = idx k' := hg (Subtype.ext h₁)
  have h₃ : (idx k).val = (idx k').val := congrArg Fin.val h₂
  exact Fin.ext h₃

end Lower

/-! ## Step 4: the upper bound, through the partners of the positive leaves -/

section Upper

/-- **The sign of the leaf at a route**: `true` at a positive atom. -/
def sgnAt (B : Formula) (π : List Branch) : Bool :=
  match B.at? π with
  | some (.atom _) => true
  | _ => false

/-- **The sign of a leaf of `⊢ Γ`.** -/
def sequentLeafSign (Γ : List Formula) (y : SequentVertex) : Bool :=
  match Γ[y.1]? with
  | some B => sgnAt B y.2
  | none => false

/-- **The positive leaves of `⊢ Γ`**, in the order of `leafVertices`. -/
def posLeaves (Γ : List Formula) : List SequentVertex :=
  (leafVertices Γ 0).filter (sequentLeafSign Γ)

/-- **The negative leaves of `⊢ Γ`**, in the same order. -/
def negLeaves (Γ : List Formula) : List SequentVertex :=
  (leafVertices Γ 0).filter fun y => !sequentLeafSign Γ y

theorem leafSign_of_isVertex {Γ : List Formula} {y : SequentVertex} {C : Formula}
    (h : IsVertex Γ y C) : sequentLeafSign Γ y = C.IsPositiveAtom := by
  obtain ⟨B, hB, hC⟩ := h
  unfold sequentLeafSign sgnAt
  rw [hB]
  simp only [hC]
  cases C <;> rfl

theorem signs_of_joinsDual {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L)
    {e : SequentVertex × SequentVertex} (he : e ∈ L) :
    sequentLeafSign Γ e.2 = !sequentLeafSign Γ e.1 := by
  obtain ⟨C, h₁, hC, h₂⟩ := hd e he
  rw [leafSign_of_isVertex h₁, leafSign_of_isVertex h₂]
  cases C <;> simp_all [Formula.IsAtomic, Formula.dual, Formula.IsPositiveAtom]

/-- **Each pair with its positive end first.** -/
def orientPos (Γ : List Formula) (e : SequentVertex × SequentVertex) :
    SequentVertex × SequentVertex :=
  if sequentLeafSign Γ e.1 then e else (e.2, e.1)

theorem orientPos_signs {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L)
    {e : SequentVertex × SequentVertex} (he : e ∈ L) :
    sequentLeafSign Γ (orientPos Γ e).1 = true ∧ sequentLeafSign Γ (orientPos Γ e).2 = false := by
  have hs := signs_of_joinsDual hd he
  unfold orientPos
  split
  · next h => exact ⟨h, by rw [hs, h]; rfl⟩
  · next h =>
      have h' : sequentLeafSign Γ e.1 = false := by simpa using h
      show sequentLeafSign Γ e.2 = true ∧ sequentLeafSign Γ e.1 = false
      exact ⟨by rw [hs, h']; rfl, h'⟩

/-- **The partner of `y`** in a list of pairs: the second end of the first pair with first end
`y` (`y` itself if there is none). -/
def partner (M : Links) (y : SequentVertex) : SequentVertex :=
  ((M.find? fun e => e.1 == y).map Prod.snd).getD y

theorem partner_eq : ∀ {M : Links}, (M.map Prod.fst).Nodup →
    ∀ {e : SequentVertex × SequentVertex}, e ∈ M → partner M e.1 = e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | f :: M, h, e, he => by
      obtain ⟨hf, hM⟩ := List.nodup_cons.mp h
      rcases List.mem_cons.mp he with rfl | he'
      · simp [partner]
      · have hne : f.1 ≠ e.1 := fun e' => hf (e' ▸ List.mem_map_of_mem he')
        have hb : (f.1 == e.1) = false := beq_false_of_ne hne
        have ih := partner_eq hM he'
        unfold partner at ih ⊢
        simp only [List.find?_cons, hb]
        exact ih

/-- **The partners of the positive leaves**, each pair turned positive end first (`orientPos`).
For a linking that joins duals they are a permutation of the negative leaves (`enc_perm`), and they
determine the linking up to the orientation and order of its pairs (`linkEquiv_of_enc`). -/
def positivePartners (Γ : List Formula) (L : Links) : List SequentVertex :=
  (posLeaves Γ).map (partner (L.map (orientPos Γ)))

/-- **The canonical form of a linking**: each positive leaf with its partner, in order. -/
def canonLinking (Γ : List Formula) (L : Links) : Links :=
  (posLeaves Γ).map fun y => (y, partner (L.map (orientPos Γ)) y)

theorem flatMap_ends_perm : ∀ M : Links,
    (M.flatMap fun e => [e.1, e.2]).Perm (M.map Prod.fst ++ M.map Prod.snd)
  | [] => List.Perm.refl _
  | e :: M => by
      rw [List.flatMap_cons, List.map_cons, List.map_cons]
      exact ((flatMap_ends_perm M).cons e.2).cons e.1 |>.trans
        ((List.perm_middle).symm.cons e.1)

theorem flatMap_ends_orient (Γ : List Formula) : ∀ L : Links,
    ((L.map (orientPos Γ)).flatMap fun e => [e.1, e.2]).Perm (L.flatMap fun e => [e.1, e.2])
  | [] => List.Perm.refl _
  | e :: L => by
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
      refine List.Perm.append ?_ (flatMap_ends_orient Γ L)
      unfold orientPos
      split
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _

theorem reorient_orientPos (Γ : List Formula) : ∀ L : Links, Reorient L (L.map (orientPos Γ))
  | [] => .nil
  | e :: L => .cons (by unfold orientPos; split <;> simp) (reorient_orientPos Γ L)

section Linking

variable {Γ : List Formula} {L : Links} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
include hL hd

/-- **The positive ends are the positive leaves**, up to order. -/
theorem map_fst_orientPos_perm : ((L.map (orientPos Γ)).map Prod.fst).Perm (posLeaves Γ) := by
  have h := ((flatMap_ends_perm _).symm.trans (flatMap_ends_orient Γ L)).trans hL
  have h' := h.filter (sequentLeafSign Γ)
  have e₁ : ((L.map (orientPos Γ)).map Prod.fst).filter (sequentLeafSign Γ) =
      (L.map (orientPos Γ)).map Prod.fst := List.filter_eq_self.mpr fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (orientPos_signs hd he₀).1
  have e₂ : ((L.map (orientPos Γ)).map Prod.snd).filter (sequentLeafSign Γ) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simp [(orientPos_signs hd he₀).2]
  rw [List.filter_append, e₁, e₂, List.append_nil] at h'
  exact h'

/-- **The negative ends are the negative leaves**, up to order. -/
theorem map_snd_orientPos_perm : ((L.map (orientPos Γ)).map Prod.snd).Perm (negLeaves Γ) := by
  have h := ((flatMap_ends_perm _).symm.trans (flatMap_ends_orient Γ L)).trans hL
  have h' := h.filter (fun y => !sequentLeafSign Γ y)
  have e₁ : ((L.map (orientPos Γ)).map Prod.fst).filter (fun y => !sequentLeafSign Γ y) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simp [(orientPos_signs hd he₀).1]
  have e₂ : ((L.map (orientPos Γ)).map Prod.snd).filter (fun y => !sequentLeafSign Γ y) =
      (L.map (orientPos Γ)).map Prod.snd := List.filter_eq_self.mpr fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    simp [(orientPos_signs hd he₀).2]
  rw [List.filter_append, e₁, e₂, List.nil_append] at h'
  exact h'

theorem nodup_map_fst_orientPos : ((L.map (orientPos Γ)).map Prod.fst).Nodup :=
  (List.Perm.nodup_iff (map_fst_orientPos_perm hL hd)).mpr
    ((leafVertices_nodup Γ 0).sublist List.filter_sublist)

/-- **The partners of the positive leaves are a permutation of the negative leaves.** -/
theorem enc_perm : (positivePartners Γ L).Perm (negLeaves Γ) := by
  have hp := map_fst_orientPos_perm hL hd
  have e : ((L.map (orientPos Γ)).map Prod.fst).map (partner (L.map (orientPos Γ))) =
      (L.map (orientPos Γ)).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => partner_eq (nodup_map_fst_orientPos hL hd) he
  exact ((hp.symm.map _).trans (e ▸ List.Perm.refl _)).trans (map_snd_orientPos_perm hL hd)

/-- **A linking is its canonical form**, up to the orientation and order of its pairs. -/
theorem linkEquiv_canon : LinkEquiv L (canonLinking Γ L) := by
  refine (LinkEquiv.of_reorient (reorient_orientPos Γ L)).trans
    ⟨L.map (orientPos Γ), Reorient.refl _, ?_⟩
  have e : L.map (orientPos Γ) =
      ((L.map (orientPos Γ)).map Prod.fst).map fun y => (y, partner (L.map (orientPos Γ)) y) := by
    rw [List.map_map]
    conv => lhs; rw [← List.map_id (L.map (orientPos Γ))]
    exact List.map_congr_left fun e he => by
      simp [partner_eq (nodup_map_fst_orientPos hL hd) he]
  rw [e]
  exact (map_fst_orientPos_perm hL hd).map _

end Linking

/-- **The partners determine the linking**, up to the orientation and order of its pairs. -/
theorem linkEquiv_of_enc {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) (hL' : IsLinking Γ L') (hd' : JoinsDual Γ L')
    (e : positivePartners Γ L = positivePartners Γ L') : LinkEquiv L L' := by
  have hc : canonLinking Γ L = canonLinking Γ L' :=
    List.map_congr_left fun y hy => by rw [(List.map_inj_left.mp e) y hy]
  exact (linkEquiv_canon hL hd).trans (hc ▸ (linkEquiv_canon hL' hd').symm)

/-- **A G-net on a sequent of degree `0` is the vehicle of a correct linking**, up to `~E` (the
model's `isSignTestedArrow_degree_zero_iff` and `exists_correctLinking`, static). -/
theorem exists_linking_of_degree_zero {Γ : List Formula} (hd : listDefect Γ = 0)
    (N : GNet (rootPlacement Γ 0)) :
    ∃ L, IsCorrectLinking Γ L ∧ ErasedEquivalent N.stars (vehicle Γ L) := by
  have h₀ : degree (rootPlacement Γ 0) = 0 := by rw [degree_rootPlacement]; exact hd
  obtain ⟨-, Φ', hΦ', e⟩ := isSignTestedArrow_degree_zero_iff.mp ⟨GNet.over N, h₀⟩
  obtain ⟨L, hL, hp⟩ := exists_correctLinking hΦ'
  exact ⟨L, hL, e.trans (ErasedEquivalent.of_equivalent hp)⟩

/-- **Step 4, the upper bound, for every sequent of degree `0`**: at most `k!` elements of
`NetE Γ`, as an injection into `Fin k!`, `k` the number of negative leaves. -/
theorem netE_upperBound {Γ : List Formula} (hd : listDefect Γ = 0) :
    ∃ f : NetE Γ → Fin (factorial (negLeaves Γ).length), Function.Injective f := by
  have rep : ∀ q : NetE Γ, ∃ N, Quotient.mk (gnetSetoid Γ) N = q := Quotient.exists_rep
  let L : NetE Γ → Links := fun q =>
    Classical.choose (exists_linking_of_degree_zero hd (Classical.choose (rep q)))
  have hLq : ∀ q, IsCorrectLinking Γ (L q) ∧
      ErasedEquivalent (Classical.choose (rep q)).stars (vehicle Γ (L q)) := fun q =>
    Classical.choose_spec (exists_linking_of_degree_zero hd (Classical.choose (rep q)))
  let F : NetE Γ → {s // s ∈ allPerms (negLeaves Γ)} := fun q =>
    ⟨positivePartners Γ (L q), mem_allPerms.mpr (enc_perm (hLq q).1.linking (hLq q).1.dual)⟩
  have hF : Function.Injective F := by
    intro q q' e
    have he : positivePartners Γ (L q) = positivePartners Γ (L q') := congrArg Subtype.val e
    have hle := linkEquiv_of_enc (hLq q).1.linking (hLq q).1.dual (hLq q').1.linking
      (hLq q').1.dual he
    have hv := ErasedEquivalent.of_plainSite
      ((vehicle_plainSiteEquivalent_iff (hLq q).1 (hLq q').1).mpr hle)
    have hn : ErasedEquivalent (Classical.choose (rep q)).stars
        (Classical.choose (rep q')).stars := ((hLq q).2.trans hv).trans (hLq q').2.symm
    rw [← Classical.choose_spec (rep q), ← Classical.choose_spec (rep q')]
    exact Quotient.sound hn
  obtain ⟨g, hg⟩ := exists_injective_fin_of_mem (allPerms (negLeaves Γ))
  have hM : (allPerms (negLeaves Γ)).length = factorial (negLeaves Γ).length := length_allPerms _
  refine ⟨fun q => ⟨(g (F q)).val, hM ▸ (g (F q)).isLt⟩, fun q q' e => hF (hg (Fin.ext ?_))⟩
  have e' := congrArg Fin.val e
  simpa using e'

/-! ### Counting the negative leaves -/

/-- **The number of positive leaves of a formula**, its atoms `Xᵢ`. -/
def posCount : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 0
  | .tensor a b => posCount a + posCount b
  | .par a b => posCount a + posCount b

/-- **The number of negative leaves of a formula**, its negated atoms `Xᵢ^⊥`. -/
def negCount : Formula → Nat
  | .atom _ => 0
  | .negAtom _ => 1
  | .tensor a b => negCount a + negCount b
  | .par a b => negCount a + negCount b

theorem negCount_dual : ∀ C : Formula, negCount C.dual = posCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, negCount, posCount, negCount_dual a, negCount_dual b]
  | .par a b => by simp only [Formula.dual, negCount, posCount, negCount_dual a, negCount_dual b]

theorem posCount_dual : ∀ C : Formula, posCount C.dual = negCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, negCount, posCount, posCount_dual a, posCount_dual b]
  | .par a b => by simp only [Formula.dual, negCount, posCount, posCount_dual a, posCount_dual b]

theorem length_filter_routes : ∀ B : Formula,
    ((routes B).filter fun π => !sgnAt B π).length = negCount B
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [routes, List.filter_append, List.filter_map, List.length_append, List.length_map,
        negCount]
      rw [← length_filter_routes a, ← length_filter_routes b]
      rfl
  | .par a b => by
      simp only [routes, List.filter_append, List.filter_map, List.length_append, List.length_map,
        negCount]
      rw [← length_filter_routes a, ← length_filter_routes b]
      rfl

theorem length_negLeaves_pair (C P : Formula) :
    (negLeaves [C, P]).length = negCount C + negCount P := by
  simp only [negLeaves, leafVertices, List.append_nil, List.filter_append, List.filter_map,
    List.length_append, List.length_map]
  rw [← length_filter_routes C, ← length_filter_routes P]
  rfl

theorem posCount_tensorPow (x : Nat) : ∀ n, posCount (tensorPow x n) = n + 1
  | 0 => rfl
  | n + 1 => by simp only [tensorPow, posCount, posCount_tensorPow x n]; omega

theorem negCount_tensorPow (x : Nat) : ∀ n, negCount (tensorPow x n) = 0
  | 0 => rfl
  | n + 1 => by simp only [tensorPow, negCount, negCount_tensorPow x n]

/-- **`⊢ Γ_{n+1}^⊥, P` has `(n + 1) + pos(A) + neg(P)` negative leaves.** -/
theorem length_negLeaves_testObject (x : Nat) (A P : Formula) (n : Nat) :
    (negLeaves [(testObject x A n).dual, P]).length = n + 1 + (posCount A + negCount P) := by
  rw [length_negLeaves_pair, dual_testObject]
  simp only [negCount, negCount_dual, negCount_tensorPow, posCount_tensorPow]
  omega

/-- **Step 4 for the test objects**: `|S(Γ_{n+1}, P)| ≤ (n + 1 + m)!`, `m = pos(A) + neg(P)`,
when `c(P) = c(A)`. -/
theorem sHom_testObject_upperBound (x : Nat) {A P : Formula} (hc : charge P = charge A)
    (n : Nat) :
    ∃ g : SHom (testObject x A n) P → Fin (factorial (n + 1 + (posCount A + negCount P))),
      Function.Injective g := by
  have h := netE_upperBound (listDefect_testObject x A n hc)
  rwa [length_negLeaves_testObject] at h

end Upper

/-! ## Theorem 1 and its corollaries -/

section Theorem

/-- **Q's Theorem 1**: if `S(A, P) ≠ ∅` and `S(P, A) ≠ ∅`, then for every atom `X` and all large
`N = n + 1`, no map `S(Γ_N, A) × S(Γ_N, A) → S(Γ_N, P)` is injective: there are fewer arrows
`Γ_N → P` than pairs of arrows `Γ_N → A`. Any map, not only a pairing. Static: no composition and
no `hMGU`. -/
theorem not_injective_pairing_testObject (x : Nat) {A P : Formula} (hAP : Nonempty (SHom A P))
    (hPA : Nonempty (SHom P A)) :
    ∃ n₀, ∀ n, n₀ ≤ n →
      ¬ ∃ f : SHom (testObject x A n) A × SHom (testObject x A n) A → SHom (testObject x A n) P,
        Function.Injective f := by
  have hc := charge_eq_of_sHom hAP hPA
  obtain ⟨N₀, hN₀⟩ := exists_factorial_add_lt_sq (posCount A + negCount P)
  refine ⟨N₀, fun n hn => ?_⟩
  exact not_injective_sq (sHom_testObject_lowerBound x A n)
    (sHom_testObject_upperBound x hc n) (hN₀ (n + 1) (by omega))

/-- **The counts of Theorem 1**, as injections: for `c(P) = c(A)`, `|S(Γ_{n+1}, A)| ≥ (n + 1)!`,
`|S(Γ_{n+1}, P)| ≤ (n + 1 + m)!` with `m = pos(A) + neg(P)`, and `(N + m)! < N!²` for all large
`N`. -/
theorem testObject_counts (x : Nat) {A P : Formula} (hc : charge P = charge A) (n : Nat) :
    (∃ f : Fin (factorial (n + 1)) → SHom (testObject x A n) A, Function.Injective f) ∧
      (∃ g : SHom (testObject x A n) P → Fin (factorial (n + 1 + (posCount A + negCount P))),
        Function.Injective g) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → factorial (N + (posCount A + negCount P)) < factorial N * factorial N :=
  ⟨sHom_testObject_lowerBound x A n, sHom_testObject_upperBound x hc n,
    exists_factorial_add_lt_sq _⟩

/-- **Q's (a), with no composition**: for no `A` and `P` is there, for every object `B`, a
surjection `S(B, P) → S(B, A) × S(B, A)`, whatever the maps. In particular no bijections, natural or
not. -/
theorem no_surjective_pairing (A P : Formula) :
    ¬ ∀ B : Formula, ∃ Φ : SHom B P → SHom B A × SHom B A, Function.Surjective Φ := by
  intro h
  obtain ⟨idA⟩ := sHom_self_nonempty A
  obtain ⟨idP⟩ := sHom_self_nonempty P
  obtain ⟨ΦA, hΦA⟩ := h A
  have hAP : Nonempty (SHom A P) := ⟨Classical.choose (hΦA (idA, idA))⟩
  obtain ⟨ΦP, -⟩ := h P
  have hPA : Nonempty (SHom P A) := ⟨(ΦP idP).1⟩
  obtain ⟨n₀, hn₀⟩ := not_injective_pairing_testObject 0 hAP hPA
  obtain ⟨Φ, hΦ⟩ := h (testObject 0 A n₀)
  refine hn₀ n₀ (Nat.le_refl _) ⟨fun pr => Classical.choose (hΦ pr), fun pr pr' e => ?_⟩
  rw [← Classical.choose_spec (hΦ pr), ← Classical.choose_spec (hΦ pr')]
  exact congrArg Φ e

/-- **The composite `g ∘ f`** of `f : B → P` and `g : P → A`: the model's `netCompE`, the wired
cut along `P`. -/
noncomputable def sComp (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {B P A : Formula} (f : SHom B P) (g : SHom P A) : SHom B A :=
  netCompE hMGU P (Ψ₁ := []) (Ψ₂ := [A]) (Δ₁ := [B.dual]) (Δ₂ := []) g f

/-- **Q's (a), as stated, with the model's composition**: for no `A` is there an object `P` with
`π₁, π₂ : P → A` making `f ↦ (π₁ ∘ f, π₂ ∘ f)` a bijection `S(B, P) → S(B, A)²` for every `B`. This
is the product of `A` with itself; products `A × B` with `A ≠ B` are not covered. `hMGU` is needed
to define the composition only; the proof does not use it. -/
theorem no_binary_product
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula) :
    ¬ ∃ (P : Formula) (π₁ π₂ : SHom P A), ∀ B : Formula,
      Function.Injective (fun f : SHom B P => (sComp hMGU f π₁, sComp hMGU f π₂)) ∧
        Function.Surjective (fun f : SHom B P => (sComp hMGU f π₁, sComp hMGU f π₂)) := by
  rintro ⟨P, π₁, π₂, h⟩
  exact no_surjective_pairing A P fun B => ⟨_, (h B).2⟩

/-- **Q's (b)**: for an atom `X`, no object `P` has bijections `S(B, P) ≅ S(B, X) × S(B, X)` for
every `B`, natural or not; so no object represents `S(−, X) × S(−, X)`. -/
theorem not_representable_sq (i : Nat) :
    ¬ ∃ P : Formula, ∀ B : Formula,
      ∃ Φ : SHom B P → SHom B (.atom i) × SHom B (.atom i),
        Function.Injective Φ ∧ Function.Surjective Φ := by
  rintro ⟨P, h⟩
  exact no_surjective_pairing (.atom i) P fun B =>
    let ⟨Φ, hΦ⟩ := h B
    ⟨Φ, hΦ.2⟩

end Theorem

end TranscendentalSyntax.MLL.LocalisedStellar
