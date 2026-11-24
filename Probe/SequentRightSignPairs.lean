import Probe.SequentLiteral

/-!
# Probe (research only, #58 C3): (A4), right-sign pairs unify, for every sequent member

Stage 4 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`): step
(A4) of the study (#58 issuecomment-7124748856), at the generality of an apart placement.

- (A4) (`placed_unifiable_rightSign_pair`, `sequent_unifiable_rightSign_pair`). Let `Φ` be a member
  of `placed Θ`, `Θ` apart, and `T` a test of the placement (`placedTests Θ T`). At a site `ℓ`, the
  ray of `T` of the test sign `!placedSign Θ ℓ` (payload `t`) and the ray of `Φ` of the member sign
  `placedSign Θ ℓ` (payload `s`) unify: `Unifiable t s`. The site need not be assumed to be one of
  the placement: `T`'s ray puts it there.
- The test of a formula inside `T` (`exists_tests_of_placedTests_rayRef`). `T` is a pre-tensor of
  one test of each formula of `Θ`, so its ray at `ℓ` is a ray of a test `T₁` of the formula
  `(C, w) ∈ Θ` that owns `ℓ`, with the same payload; there `placedSign Θ ℓ` is `C`'s leaf sign.
- The route of the study, by the literal `L` at `ℓ` (placed at `v`, so `ℓ` is `v`'s address,
  `eq_address_of_literalAt`).
  - At a leaf of `Xⱼ`: `T₁`'s payload `t` unifies with `j·Y` (`unifiable_of_literalAt` for `C`
    and `T₁`, the generator `[+ℓ(j·Y)]` a member of `Xⱼ`), so `[−ℓ(t)]` is a test of `Xⱼ`
    (`oneRay_test`), and (A4*) (`placed_unifiable_of_literalAt`) gives `Unifiable t s`.
  - At a leaf of `Xⱼ^⊥`: (A4*) at the generator payload `j·Y` gives `Unifiable (j·Y) s`
    (`placed_unifiable_index_negAtom`), so `[−ℓ(s)]` is a member of `Xⱼ^⊥` (`oneRay_test`), and
    `unifiable_of_literalAt` for `C` and `T₁` gives `Unifiable s t`.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## The literal at a site, and the test of a formula inside a placed test -/

section Tests

/-- **The site of a leaf is the address of its literal's vertex.** -/
theorem eq_address_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v → ℓ = .address v
  | .atom _, _, _, _, _, ⟨_, hv, hℓ⟩ => hv ▸ hℓ
  | .negAtom _, _, _, _, _, ⟨_, hv, hℓ⟩ => hv ▸ hℓ
  | .tensor _ _, _, _, _, _, h => h.elim eq_address_of_literalAt eq_address_of_literalAt
  | .par _ _, _, _, _, _, h => h.elim eq_address_of_literalAt eq_address_of_literalAt

/-- **Every ray of a test of a placement is a ray of a test of one of its formulas**, with the
same position in its star. -/
theorem exists_tests_of_placedTests_rayRef : ∀ (Θ : Placement) {T : RawConstellation signature},
    placedTests Θ T → ∀ {k p : Nat} {x : Term signature}, T.rayRef k p = some x →
      ∃ (C : Formula) (w : SequentVertex) (T₁ : RawConstellation signature) (k₁ : Nat),
        (C, w) ∈ Θ ∧ tests C w T₁ ∧ T₁.rayRef k₁ p = some x
  | [], _, rfl, _, _, _, hx => by simp [rayRef_emptySide] at hx
  | (C, w) :: Θ, _, ⟨T₁, T', hT₁, hT', rfl⟩, k, p, x, hx => by
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact ⟨C, w, T₁, k / 2, List.mem_cons_self, hT₁, hx⟩
      · obtain ⟨C', w', T₂, k₂, hc, hT₂, hx'⟩ := exists_tests_of_placedTests_rayRef Θ hT' hx
        exact ⟨C', w', T₂, k₂, List.mem_cons_of_mem _ hc, hT₂, hx'⟩

end Tests

/-! ## (A4*) at the generator payload of a negative leaf, for a placement -/

section Index

/-- **(A4*) at a leaf of `Xᵢ^⊥` of a formula of `Θ`**: the negative ray of a member of `placed Θ`
there unifies with `i·Y`, which `Xᵢ^⊥` admits for tests (the generator `[+ℓ(i·Y)]`). -/
theorem placed_unifiable_index_negAtom {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {ℓ : StableSite} {i : Nat} {v : SequentVertex}
    (hl : LiteralAt C w ℓ (.negAtom i) v) {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay false ℓ s)) : Unifiable (dot (indexTerm i) X) s := by
  have hσ : placedSign Θ ℓ = literalSign (.negAtom i) :=
    placedSign_eq_literalSign hΘ ⟨_, hc, _, hl⟩
  refine placed_unifiable_of_literalAt hΘ h hc hl (plainTerm_indexX i) ?_ (by rw [hσ]; exact hs)
  rw [eq_address_of_literalAt hl,
    show tests (.negAtom i) v = interp (.atom i) v from tests_dual (.atom i) v]
  exact generators_mem _ (.inr rfl)

end Index

/-! ## (A4): right-sign pairs unify -/

section RightSign

/-- **(A4), for an apart placement.** For a member `Φ` of `placed Θ` and a test `T` of the
placement, at a site `ℓ`, `T`'s ray of the test sign `!placedSign Θ ℓ` and `Φ`'s ray of the member
sign `placedSign Θ ℓ` unify. -/
theorem placed_unifiable_rightSign_pair {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T)
    {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (placedSign Θ ℓ) ℓ s)) : Unifiable t s := by
  obtain ⟨C, w, T₁, k₁, hc, hT₁, ht₁⟩ := exists_tests_of_placedTests_rayRef Θ hT ht
  have hℓ : formulaSites C w ℓ := (hT₁.1.2.rayRef_siteRay ht₁).2
  obtain ⟨L, v, hl⟩ := exists_literalAt C w ℓ hℓ
  have hσL : placedSign Θ ℓ = literalSign L := placedSign_eq_literalSign hΘ ⟨_, hc, _, hl⟩
  have ht₁' : T₁.rayRef k₁ p = some (siteRay (!leafSign C w ℓ) ℓ t) := by
    rw [← placedSign_eq_leafSign hΘ hc hℓ]; exact ht₁
  have pt : PlainTerm t := (hT₁.1.2.rayRef_siteRay ht₁).1
  have ps : PlainTerm s := (h.1.2.rayRef_siteRay hs).1
  have hℓv := eq_address_of_literalAt hl
  rcases atom_or_negAtom_of_literalAt hl with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- a leaf of `Xⱼ`: the test's payload is a test payload of `Xⱼ`, then (A4*)
    have hti : Unifiable (dot (indexTerm j) X) t :=
      unifiable_of_literalAt C w hT₁ hl (plainTerm_indexX j)
        (show basis j (.address v) (oneRay true ℓ (dot (indexTerm j) X)) by
          rw [hℓv]; exact generators_mem _ (.inr rfl)) ht₁'
    exact placed_unifiable_of_literalAt hΘ h hc hl pt
      (show tests (.atom j) v (oneRay false ℓ t) by rw [hℓv]; exact oneRay_test pt hti.symm) hs
  · -- a leaf of `Xⱼ^⊥`: (A4*) types the member's payload, then the test's forcing
    have hsi : Unifiable (dot (indexTerm j) X) s :=
      placed_unifiable_index_negAtom hΘ h hc hl (by rw [hσL] at hs; exact hs)
    exact (unifiable_of_literalAt C w hT₁ hl ps
      (show interp (.negAtom j) v (oneRay false ℓ s) by
        rw [hℓv]; exact oneRay_test ps hsi.symm) ht₁').symm

/-- **(A4), for a sequent**, at its root placement. -/
theorem sequent_unifiable_rightSign_pair {Γ : List Formula} {Φ T : RawConstellation signature}
    (h : sequent Γ Φ) (hT : placedTests (rootPlacement Γ 0) T) {ℓ : StableSite}
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign (rootPlacement Γ 0) ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (placedSign (rootPlacement Γ 0) ℓ) ℓ s)) :
    Unifiable t s :=
  placed_unifiable_rightSign_pair (rootPlacement_apart Γ 0) h hT ht hs

end RightSign

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
