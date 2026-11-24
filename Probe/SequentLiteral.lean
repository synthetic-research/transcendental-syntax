import Experiments.LocalisedStellar.BalancedCompleteness
import Probe.SequentTestSide

/-!
# Probe (research only, #58 C3): (A4*), forcing at a leaf for every sequent member

Stage 3 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`): the
key lemma (A4*) of the study (#58 issuecomment-7124748856), the sequent-level form of
`LocalisedStellar.unifiable_of_literalAt`.

- (A4*) (`placed_unifiable_of_literalAt`, `sequent_unifiable_of_literalAt`,
  `sequent_unifiable_of_isVertex`). Let `Φ` be a member of `placed Θ`, `Θ` apart, and `ℓ` a leaf of
  a formula `C` of `Θ`, with the literal `L` placed at `v`. Then the ray of `Φ` at `ℓ` of the member
  sign `placedSign Θ ℓ` (at most one, by stage 1) unifies with every plain payload `w'` that the
  literal admits for tests, that is, with `[(!literalSign L) ℓ(w')]` a test of `L` at `v`.
- One-off tests with a plain payload, formula level (`exists_payloadChange_tests_of_literalAt`). A
  test of `L` at `v` is a member of `L^⊥` (`interp_dual`), so `exists_formulaWitness_literalAt`, for
  `C^⊥`, puts its payload, renamed by some `f`, in a witness of `C^⊥`'s interface; that interface
  gives a generic member `G` of `C^⊥` and its payload change `W` with `w'[f]` at `ℓ`, both tests of
  `C`. The renaming comes from the joins at the `⅋`s of `C^⊥` (the `⊗`s of `C`).
- Placement level (`exists_placedPayloadChange`). Any formula-level generic test `G` of `C` and
  payload change `W` of it, beside the generic adapted tests of the other formulas of `Θ`, give a
  generic test and a payload change of the placement, with the same payload at the same site. This
  is the induction of `exists_payloadChange_placedTests` with the formula-level one-off as an input,
  so it holds for plain payloads, not only ground ones; the extension by `addRay` is not needed
  here.
- Forcing. `Φ` is orthogonal to both placed tests (membership) and is a test side for the test
  signs (stage 1, `placed_testSide`), so `unifiable_of_payloadChange` gives `Unifiable w'[f] s`, and
  `unifiable_of_rename` removes the renaming.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
Neither (A4) itself (right-sign pairs of `Φ` and of an arbitrary test unify) nor anything after it
is attempted here.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## One-off tests with a plain payload: the formula level -/

section Formula

/-- **The sign of the dual literal** is the opposite sign. -/
theorem literalSign_dual_of_literalAt {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex} (hl : LiteralAt C w ℓ L v) :
    literalSign L.dual = !literalSign L := by
  rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

/-- **A one-off test of a formula with a plain payload.** At a leaf `ℓ` of `C` with the literal
`L` at `v`, every plain payload `w'` that `L` admits for tests (`[(!literalSign L) ℓ(w')]` a test
of `L` at `v`) is carried, renamed by some `f`, by a payload change `W` of a generic test `G` of
`C`, both tests of `C`, with the test signs of `C`. -/
theorem exists_payloadChange_tests_of_literalAt (C : Formula) (w : SequentVertex)
    {ℓ : StableSite} {L : Formula} {v : SequentVertex} (hl : LiteralAt C w ℓ L v)
    {w' : Term signature} (pw : PlainTerm w') (mw : tests L v (oneRay (!literalSign L) ℓ w')) :
    ∃ (G W : RawConstellation signature) (k p : Nat) (f : Nat → Nat), tests C w G ∧
      GenericSide G (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧ tests C w W ∧
      VehicleSide W (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      PayloadChange W G (fun ℓ => !leafSign C w ℓ) k p ℓ (Term.rename f w') := by
  have hp := hasLeafSigns_dual C w
  have hl' := literalAt_dual hl
  have mw' : interp L.dual v (oneRay (literalSign L.dual) ℓ w') := by
    rw [interp_dual, literalSign_dual_of_literalAt hl]; exact mw
  obtain ⟨W₀, G, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt C.dual w hp hl' w' pw mw'
  have I := interface_interp_of_hasLeafSigns C.dual w hp
  rw [← eq_literalSign_of_literalAt hp hl'] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.payloadChange hw hr
  obtain ⟨mG, gG⟩ := I.generic hw
  rw [interp_dual] at mG mW
  rw [formulaSites_dual] at gG vW
  exact ⟨G, W, k, p, f, mG, gG, mW, vW, oW⟩

end Formula

/-! ## One-off tests of a placement, from any one-off test of one of its formulas -/

section Placement

/-- **A formula's one-off test, beside generic tests of the other formulas, is one of the
placement**: a generic test `G` of a formula `C` of `Θ` and a payload change `W` of it at a site
`ℓ` of `C`, with the test signs of `C`, give a generic test of `Θ` and a payload change of it at
`ℓ`, with the same payload, with the test signs of `Θ`. Any payload: the induction of
`exists_payloadChange_placedTests`, with the formula-level one-off as an input. -/
theorem exists_placedPayloadChange : ∀ (Θ : Placement), PlacedApart Θ → ∀ {C : Formula}
    {w : SequentVertex}, (C, w) ∈ Θ → ∀ {G W : RawConstellation signature} {k p : Nat}
    {ℓ : StableSite} {m : Term signature}, formulaSites C w ℓ → tests C w G →
    GenericSide G (formulaSites C w) (fun ℓ => !leafSign C w ℓ) → tests C w W →
    VehicleSide W (formulaSites C w) (fun ℓ => !leafSign C w ℓ) →
    PayloadChange W G (fun ℓ => !leafSign C w ℓ) k p ℓ m →
    ∃ (G' W' : RawConstellation signature) (k' p' : Nat), placedTests Θ G' ∧
      GenericSide G' (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧ placedTests Θ W' ∧
      VehicleSide W' (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      PayloadChange W' G' (fun ℓ => !placedSign Θ ℓ) k' p' ℓ m
  | [], _, _, _, hc, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hc
  | (C', w') :: Θ, h, C, w, hc, G, W, k, p, ℓ, m, hℓ, mG, gG, mW, vW, oW => by
      obtain ⟨g', -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ h.tail
      have apart : ∀ ℓ, formulaSites C' w' ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C' w' ℓ → (!leafSign C' w' ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      rcases List.mem_cons.mp hc with e | hc
      · cases e
        refine ⟨G.disjointUnion (placedAdaptedTest (fun _ => false) Θ),
          W.disjointUnion (placedAdaptedTest (fun _ => false) Θ), 2 * k, p,
          ⟨_, _, mG, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_,
          ⟨_, _, mW, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_, ?_⟩
        · rw [placedSites_cons]
          exact (gG.congr s₁).union (g'.congr s') apart
        · rw [placedSites_cons]
          exact (vW.congr s₁).union (g'.vehicleSide.congr s') apart
        · exact oW.union_left.congr (s₁ ℓ hℓ)
      · obtain ⟨G₁, W₁, k₁, p₁, mG₁, gG₁, mW₁, vW₁, oW₁⟩ :=
          exists_placedPayloadChange Θ h.tail hc hℓ mG gG mW vW oW
        have hv : placedSites Θ ℓ := ⟨(C, w), hc, hℓ⟩
        have gC' : GenericSide (adaptedTest (fun _ => false) C' w') (formulaSites C' w')
            (fun ℓ => !leafSign C' w' ℓ) := by
          have := ((interface_interp_of_hasLeafSigns C'.dual w' (hasLeafSigns_dual C' w')).generic
            (formulaWitness_adaptedTest (fun _ => false) C' w')).2
          rwa [formulaSites_dual] at this
        refine ⟨(adaptedTest (fun _ => false) C' w').disjointUnion G₁,
          (adaptedTest (fun _ => false) C' w').disjointUnion W₁, 2 * k₁ + 1, p₁,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mG₁, rfl⟩, ?_,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mW₁, rfl⟩, ?_, ?_⟩
        · rw [placedSites_cons]
          exact (gC'.congr s₁).union (gG₁.congr s') apart
        · rw [placedSites_cons]
          exact (gC'.vehicleSide.congr s₁).union (vW₁.congr s') apart
        · exact oW₁.union_right.congr (s' ℓ hv)

/-- **One-off tests of a placement with a plain payload**: at a leaf `ℓ` of a formula `C` of `Θ`
with the literal `L` at `v`, every plain payload `w'` that `L` admits for tests is carried, renamed
by some `f`, by a payload change `W` of a generic test `G` of `Θ`, both tests of `Θ`. -/
theorem exists_placedPayloadChange_of_literalAt {Θ : Placement} (hΘ : PlacedApart Θ)
    {C : Formula} {w : SequentVertex} (hc : (C, w) ∈ Θ) {ℓ : StableSite} {L : Formula}
    {v : SequentVertex} (hl : LiteralAt C w ℓ L v) {w' : Term signature} (pw : PlainTerm w')
    (mw : tests L v (oneRay (!literalSign L) ℓ w')) :
    ∃ (G W : RawConstellation signature) (k p : Nat) (f : Nat → Nat), placedTests Θ G ∧
      GenericSide G (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧ placedTests Θ W ∧
      VehicleSide W (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      PayloadChange W G (fun ℓ => !placedSign Θ ℓ) k p ℓ (Term.rename f w') := by
  obtain ⟨G, W, k, p, f, mG, gG, mW, vW, oW⟩ :=
    exists_payloadChange_tests_of_literalAt C w hl pw mw
  obtain ⟨G', W', k', p', mG', gG', mW', vW', oW'⟩ :=
    exists_placedPayloadChange Θ hΘ hc (formulaSites_of_literalAt hl) mG gG mW vW oW
  exact ⟨G', W', k', p', f, mG', gG', mW', vW', oW'⟩

end Placement

/-! ## (A4*): the member-sign ray at a leaf unifies with every admitted test payload -/

section Forcing

/-- **(A4*), for an apart placement.** For a member `Φ` of `placed Θ` and a leaf `ℓ` of a formula
`C` of `Θ` with the literal `L` at `v`, the ray of `Φ` at `ℓ` of the member sign `placedSign Θ ℓ`
unifies with every plain payload `w'` that `L` admits for tests. -/
theorem placed_unifiable_of_literalAt {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {ℓ : StableSite} {L : Formula} {v : SequentVertex}
    (hl : LiteralAt C w ℓ L v) {w' : Term signature} (pw : PlainTerm w')
    (mw : tests L v (oneRay (!literalSign L) ℓ w')) {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ s)) : Unifiable w' s := by
  obtain ⟨G, W, k₀, p₀, f, mG, gG, mW, vW, oW⟩ :=
    exists_placedPayloadChange_of_literalAt hΘ hc hl pw mw
  have ht : Φ.rayRef k p = some (siteRay (!(fun ℓ => !placedSign Θ ℓ) ℓ) ℓ s) := by
    simp only [Bool.not_not]; exact hs
  exact unifiable_of_rename
    (unifiable_of_payloadChange gG (placed_testSide hΘ h) (h.2 _ mG) vW oW (h.2 _ mW) ht)

/-- **(A4*), for a sequent**, at its root placement. -/
theorem sequent_unifiable_of_literalAt {Γ : List Formula} {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {C : Formula} {w : SequentVertex} (hc : (C, w) ∈ rootPlacement Γ 0)
    {ℓ : StableSite} {L : Formula} {v : SequentVertex} (hl : LiteralAt C w ℓ L v)
    {w' : Term signature} (pw : PlainTerm w') (mw : tests L v (oneRay (!literalSign L) ℓ w'))
    {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay (placedSign (rootPlacement Γ 0) ℓ) ℓ s)) :
    Unifiable w' s :=
  placed_unifiable_of_literalAt (rootPlacement_apart Γ 0) h hc hl pw mw hs

/-- **(A4*), at a leaf of `⊢ Γ`**: for a member `Φ` of `⟦⊢ Γ⟧ᵒ` and a leaf `x` of `⊢ Γ` with the
literal `L`, the ray of `Φ` at `x` of the literal's sign unifies with every plain payload `w'`
with `[(!literalSign L) x(w')]` a test of `L` at `x`. -/
theorem sequent_unifiable_of_isVertex {Γ : List Formula} {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {x : SequentVertex} {L : Formula} (hx : IsVertex Γ x L)
    (hL : L.IsAtomic = true) {w' : Term signature} (pw : PlainTerm w')
    (mw : tests L x (oneRay (!literalSign L) (.address x) w')) {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay (literalSign L) (.address x) s)) : Unifiable w' s := by
  obtain ⟨B, hB, hat⟩ := hx
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have hl := literalAt_of_at B (x.1, []) x.2 hat hL
  simp only [List.nil_append] at hl
  have hsign : placedSign (rootPlacement Γ 0) (.address x) = literalSign L :=
    placedSign_eq_literalSign (rootPlacement_apart Γ 0) ⟨_, hc, _, hl⟩
  exact sequent_unifiable_of_literalAt h hc hl pw mw (by rw [hsign]; exact hs)

/-- **An instance at a leaf of `Xᵢ`**: the positive ray of a member of `⟦⊢ Γ⟧ᵒ` there unifies with
`i·Y`, which `Xᵢ` admits for tests (`[−x(i·Y)]`, `oneRay_test`). -/
theorem sequent_unifiable_index_atom {Γ : List Formula} {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {x : SequentVertex} {i : Nat} (hx : IsVertex Γ x (.atom i)) {k p : Nat}
    {s : Term signature} (hs : Φ.rayRef k p = some (siteRay true (.address x) s)) :
    Unifiable (dot (indexTerm i) X) s :=
  sequent_unifiable_of_isVertex h hx rfl (plainTerm_indexX i)
    (oneRay_test (plainTerm_indexX i) ⟨Term.var, Term.var, rfl⟩) hs

/-- **An instance at a leaf of `Xᵢ^⊥`**: the negative ray of a member of `⟦⊢ Γ⟧ᵒ` there unifies
with `i·Y`, which `Xᵢ^⊥` admits for tests (`[+x(i·Y)]`, a generator of `Ωᵒ_i(x)`, which is the
tests of `Xᵢ^⊥`). -/
theorem sequent_unifiable_index_negAtom {Γ : List Formula} {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {x : SequentVertex} {i : Nat} (hx : IsVertex Γ x (.negAtom i)) {k p : Nat}
    {s : Term signature} (hs : Φ.rayRef k p = some (siteRay false (.address x) s)) :
    Unifiable (dot (indexTerm i) X) s :=
  sequent_unifiable_of_isVertex h hx rfl (plainTerm_indexX i)
    (by
      rw [show tests (.negAtom i) x = interp (.atom i) x from tests_dual (.atom i) x]
      exact generators_mem _ (.inr rfl))
    hs

end Forcing

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
