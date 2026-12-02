import Experiments.CaseTyped.ProductExecutions

/-!
# R_c⁺: the copy law in `×` form

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves D-5's copy law in `×` form, the target
`copyLawProduct`.

**What it proves.** For a non-empty R_c-shaped `f : A → B` between generated types, at
`{(0, []) : A, (3, []) : B × B}`:
- *per pair, with no `HMGU`*: every execution `E₁` of `Diag_B ∘ f`, every `f × f` and every
  execution `E₂` of `(f × f) ∘ Diag_A` are `≃_c` iff `R_f` is functional (`prodPair_equivC_iff`),
  in symmetry with R1's `×` pair (`CaseTyped.ProductLiteralCopyLaw`);
- *with principal unifiers*, every execution of `Diag_B ∘ f` is `≃_c` to every execution of
  `(f × f) ∘ Diag_A`, for every `f × f`, iff `R_f` is functional (`copy_law_product`,
  `copyLawProduct_holds`), the per-pair form at executions that exist.
The first's joint relation is the diagonal `{(x, pair(y, y)) : (x, y) ∈ R_f}`
(`diagOut_execution`), the second's the square `{(x, pair(y, y')) : (x, y), (x, y') ∈ R_f}`
(`diagIn_prodTwice_jointRel_iff`), read from the actual scoped principal solutions of every class.
(⇐) by RIT along the correspondence of the two (`equivC_of_jointRel`); (⇒) by the joint probe at
`(x, pair(y, y'))`, which the second passes, so the first does, so `pair(y, y') = pair(z, z)`, and
`y = y'` by `pair`'s injectivity. Empty fibres hold vacuously.

**Source contract.** DT's final report §0, l. 58 ("Diag_B∘f and (f×f)∘Diag_A are analogous, with
outputs pair(t_k, t_k) and pair(t_k, t̃_k)"), and §1.8, ll. 268–286, with l. 273 and l. 285. The
review of #493, §2: "The expected pair-valued diagonal and square characterize functionality by
constructor injectivity, including empty fibres. Use the actual scoped principal solutions". The
review of #499, 4(a): "Expose the analogue of the par per-pair iff for observational product copy,
without HMGU on an already supplied E1,F,E2. The necessity/sufficiency arguments already exist;
HMGU should enter only the all-executions iff wrapper"; and of #507, 4(b).

**What is not claimed.** The `×` form on the nose or up to erasure (R1's `×` pair, proved in
`CaseTyped.ProductLiteralCopyLaw`), a discard clause (the `×` form has none), and the universal
property of products.

**Choices made here.**
- *The location* is the target's: `{i : A, o : B × B}` with `o` at `(3, [])`, `copyLawProduct`'s.
- *The per-pair form is the primary statement*, as for R1: `copy_law_product` is derived from it,
  its statement unchanged, `HMGU` entering only through the executions' existence
  (`copyLawProduct_executions`).

**Choice.** Every declaration here uses `Classical.choice`, through Gate 0's `outputStar`, the
executions of the composites and D1-d.

**Ledger** (plan §4). Scope: base. Generated here: `prodPair_equivC_iff` (G1.D4, given S0.*,
S1.syntax and S1.wire), `copy_law_product` and `copyLawProduct_holds` (G1.D4, given S0.*,
S1.syntax, S1.wire and L.hMGU). Support: `diagIn_prodTwice_jointRel_iff` (S0.sequent). Supplied
here: nothing.

**Imports.** `CaseTyped.ProductExecutions`, for the executions of both composites and of `f × f`
(`prodTwice_execution`, `diagIn_execution`, `diagOut_execution`, `copyLawProduct_executions`),
and through it D1-d's `CaseTyped.JointRelations` (`equivC_of_jointRel`, `jointRel_of_equivC`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

section ProductLaw

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The joint relation of every execution of `(f × f) ∘ Diag_A`, from `R_f`** (support; ledger
S0.sequent; DT report l. 282, in `×` form: "R_{(f⅋f)∘δ}(c) = R_f(c)²"): `(x, w)` exactly when
`w = pair(e₁, e₂)` with `(x, e₁), (x, e₂) ∈ R_f`, the square of the fibre, empty fibres included.
The diagonal cut restricts `f × f`'s independent factors to one input. -/
theorem diagIn_prodTwice_jointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {F E : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 3] E ∧ MemberUniverse (diagLoc A B) E ∧
      SplitsWellShaped (diagLoc A B) E ∧ (∃ k, Occurs E k) ∧
      ∀ v, JointRel S (diagLoc A B) (rootSite 0) [rootSite 3] E v ↔
        ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) e₁ ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) e₂ := by
  obtain ⟨hJ, hU, hsp, hFne, hrel⟩ := prodTwice_execution O K hinh hA hB hf hne hF
  obtain ⟨k₀, hk₀⟩ := hne
  obtain ⟨c₀, e₀, h₀⟩ := exists_arrowRel_of_occurs O hA hf hk₀
  have hval : ∀ {x y : Term signature},
      ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        IsValue S A x ∧ IsValue S B y := fun h =>
    isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA)
      (arrowLocation_sortAt_output.trans hB) h
  have hdiag : ∃ c₀ w₀, IsValue S A c₀ ∧
      JointRel S (prodLoc A B) (rootSite 5) [rootSite 3] F (pairValues (pairTerm c₀ c₀) w₀) :=
    ⟨c₀, pairTerm e₀ e₀, (hval h₀).1, (hrel _).mpr ⟨c₀, c₀, e₀, e₀, rfl, rfl, h₀, h₀⟩⟩
  obtain ⟨hJE, hUE, hspE, hEne, hrelE⟩ := diagIn_execution O K hinh hJ hU hsp hFne hdiag hE
  refine ⟨hJE, hUE, hspE, hEne, fun v => ?_⟩
  rw [hrelE v, hrel]
  constructor
  · rintro ⟨-, c, d, e₁, e₂, hx, hw, hc, hd⟩
    obtain ⟨rfl, rfl⟩ := pairTerm_inj hx
    exact ⟨e₁, e₂, hw, hc, hd⟩
  · rintro ⟨e₁, e₂, hw, h₁, h₂⟩
    exact ⟨(hval h₁).1, v 0, v 0, e₁, e₂, rfl, hw, h₁, h₂⟩

/-- **Each pair of executions of the `×` pair is `≃_c` exactly when `R_f` is functional**
(generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire; DT report §0, l. 58, and §1.8,
ll. 268–286; the review of #499, 4(a): "Expose the analogue of the par per-pair iff for
observational product copy, without HMGU on an already supplied E1,F,E2"; the review of #507,
4(b)), for a non-empty R_c-shaped `f : A → B`, every execution `E₁` of `Diag_B ∘ f`, every `f × f`
and every execution `E₂` of `(f × f) ∘ Diag_A`, at `{(0, []) : A, (3, []) : B × B}`: the per-pair
form of the copy law in `×` form, as R1's `×` pair has one on the nose and up to erasure
(`prodPair_plainSiteEquivalent_iff`, `prodPair_erasedEquivalent_iff`). No `HMGU` is needed, the
executions being given. The first's joint relation is the diagonal
`{(x, pair(y, y)) : (x, y) ∈ R_f}` (`diagOut_execution`), the second's the square
`{(x, pair(y, y')) : (x, y), (x, y') ∈ R_f}` (`diagIn_prodTwice_jointRel_iff`). (⇐) by RIT
(`equivC_of_jointRel`), the diagonal and the square agreeing when `R_f` is functional; (⇒) by the
joint probe at `(x, pair(y, y'))`, which `E₂` passes, so `E₁` does, so `pair(y, y') = pair(z, z)`
and `y = y'` by `pair`'s injectivity: empty fibres hold vacuously. -/
theorem prodPair_equivC_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E₁ F E₂ : RawConstellation signature}
    (hE₁ : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E₁)
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F)
    (hE₂ : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F
      E₂) :
    EquivC (diagLoc A B) E₁ E₂ ↔
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  have hsites : (rootSite 0 :: [rootSite 3]).Nodup := by decide
  have hLi : (diagLoc A B).sites (rootSite 0) ∧ (diagLoc A B).sortAt (rootSite 0) = some A :=
    ⟨.inl rfl, union_single_sortAt_left⟩
  have hLo : ∀ o ∈ [rootSite 3], (diagLoc A B).sites o ∧
      (diagLoc A B).sortAt o = some (.prod B B) := fun o ho => by
    rw [List.mem_singleton.mp ho]
    exact ⟨.inr rfl, union_single_sortAt_right (by decide)⟩
  obtain ⟨hJ₁, hU₁, hsp₁, ⟨k₁, hk₁⟩, hrel₁⟩ := diagOut_execution O K hinh hA hB hf hne hE₁
  obtain ⟨hJ₂, hU₂, hsp₂, ⟨k₂, hk₂⟩, hrel₂⟩ :=
    diagIn_prodTwice_jointRel_iff O K hinh hA hB hf hne hF hE₂
  constructor
  · intro h x y y' hy hy'
    have hw : JointRel S (diagLoc A B) (rootSite 0) [rootSite 3] E₂
        (pairValues x (pairTerm y y')) := (hrel₂ _).mpr ⟨y, y', rfl, hy, hy'⟩
    obtain ⟨z, hz, -⟩ := (hrel₁ _).mp (jointRel_of_equivC (τo := .prod B B) O hsites hLi hLo
      hJ₂ hJ₁ hU₂ hU₁ hsp₂ hsp₁ hk₂ hk₁ (fun T hT => (h T hT).symm) hw)
    obtain ⟨e₁, e₂⟩ := pairTerm_inj hz
    exact e₁.trans e₂.symm
  · intro hfun
    refine equivC_of_jointRel O ⟨A, hLi.1, hLi.2⟩
      (fun o ho => ⟨.prod B B, (hLo o ho).1, (hLo o ho).2⟩) hJ₁ hJ₂ hU₁ hU₂ hsp₁ hsp₂ hk₁ hk₂
      fun v => ?_
    rw [hrel₁ v, hrel₂ v]
    constructor
    · rintro ⟨y, hv1, hy⟩
      exact ⟨y, y, hv1, hy, hy⟩
    · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
      refine ⟨e₁, ?_, h₁⟩
      rw [hv1, hfun _ _ _ h₂ h₁]

/-- **D-5, the copy law in `×` form** (generated; ledger G1.D4, given S0.*, S1.syntax, S1.wire,
L.hMGU; DT report §0, l. 58, and §1.8, ll. 268–286; the review of #493, §2): with principal
unifiers, for a non-empty R_c-shaped `f : A → B`, every execution of `Diag_B ∘ f` is `≃_c` to every
execution of `(f × f) ∘ Diag_A`, for every `f × f`, at `{(0, []) : A, (3, []) : B × B}`, iff `R_f`
is functional: the per-pair form (`prodPair_equivC_iff`), at executions that exist
(`copyLawProduct_executions`), so the iff cannot hold by vacuity. `HMGU` enters only here, through
the executions' existence. -/
theorem copy_law_product (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (∀ E₁ F E₂, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC (diagLoc A B) E₁ E₂) ↔
      ∀ x y y', ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y →
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y' → y = y' := by
  obtain ⟨⟨⟨E₁, hE₁⟩, -⟩, ⟨F, hF⟩, hE₂ex⟩ :=
    copyLawProduct_executions hMGU O K hinh hA hB hf hne
  obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
  exact ⟨fun h => (prodPair_equivC_iff O K hinh hA hB hf hne hE₁ hF hE₂).mp (h E₁ F E₂ hE₁ hF hE₂),
    fun h E₁ F E₂ hE₁ hF hE₂ => (prodPair_equivC_iff O K hinh hA hB hf hne hE₁ hF hE₂).mpr h⟩

end ProductLaw

/-- **`copyLawProduct` holds** (generated; ledger G1.D4; DT report §1.8, ll. 268–286): over the
generated sorts (`SortOracle.gen`, `SortCode.gen`, `sortInhabited_gen`). -/
theorem copyLawProduct_holds : copyLawProduct := by
  intro hMGU κ a b A B hA hB f hf hne
  exact copy_law_product hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne

end TranscendentalSyntax.MLL.CaseTyped
