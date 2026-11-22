# C3 step 2: Lemma 5.2 as the admissibility predicate (sets of entries, ⊥^fin, 𝒰_SN)

Setting: `hMGU`, a selection `S`, `O := OrthogonalFin hMGU S`, `U := NormalisingEntries hMGU S`, and
`ex X := rayInjectiveExecutionRaw hMGU X S` (the execution as a raw constellation).

**Predicate** (Lemma 5.2's identity for one pair):
`Lemma52Pair X Ψ := Ex((ex X) ⊎ Ψ) = Ex(X ⊎ Ψ)` on entries. It makes `O (ex X) Ψ ↔ O X Ψ`.
Check whether `Behaviours` already names this identity (`orthogonalFin_iff_of_entries` takes it as a hypothesis).

## Prop 5.23 in 𝒰_SN
For behaviours `A`, `B` relative to `U`:
`limpIn U O A B Φf ↔ U Φf ∧ ∀ Φa, A Φa → B (ex (Φf ⊎ Φa))`.
- **Hypothesis (L):** `∀ Φf Φa Φb, U Φf → A Φa → B^⊥U Φb → Lemma52Pair (Φf ⊎ Φa) Φb`.
- **Triorthogonal form:** `limpIn A B = (A ⊙ B^⊥U)^⊥U`, using `A = A^⊥⊥U`.
- **(⇒), membership in `U`.** `∅ ∈ B^⊥U`, by `lemma6_5_in` with `B ⊆ U`.
  - So `O (Φa ⊎ ∅) Φf`, and `Φf ⊎ Φa` normalises.
  - (L) at `Φb = ∅` gives `Ex(ex(Φf⊎Φa)) = Ex(Φf⊎Φa)`, up to presentation, so `ex(Φf⊎Φa) ∈ U`. No separate idempotence lemma is needed.
- **(⇒), the tests.** For each `Φb ∈ B^⊥U`: from `O (Φa ⊎ Φb) Φf`, presentation gives `O (Φf ⊎ Φa) Φb`, and (L) gives `O (ex(Φf⊎Φa)) Φb`.
- **(⇐)** goes back through (L).

## The inner closure in 𝒰_SN
`(X ⊙ W^⊥⊥U)^⊥U = (X ⊙ W)^⊥U` for `X, W ⊆ U` with some `w₀ ∈ W` that presents `∅`, given:
- **Hypothesis (L′):** `∀ Φ x v, U Φ → X x → (W v ∨ W^⊥⊥U v) → Lemma52Pair (Φ ⊎ x) v`.

For `W = B ⊙ C` with `B` and `C` behaviours relative to `U`, `∅ ⊎ ∅ ∈ W`, since every such behaviour contains `∅`.
- **⊆:** by antitonicity.
- **⊇:**
  - `w₀` gives that `Φ ⊎ x` normalises, so `ex(Φ⊎x) ∈ U` (L′ at `w₀`).
  - For each `w ∈ W`, `O (ex(Φ⊎x)) w`, so `ex(Φ⊎x) ∈ W^⊥U`.
  - So `ex(Φ⊎x) ⊥ w′` for each `w′ ∈ W^⊥⊥U`, and (L′) brings that back to `Φ ⊎ x`.

## Associativity of ⊗ in 𝒰_SN (ES2022 Prop 5.17(2))
`tensorIn A (tensorIn B C) = tensorIn (tensorIn A B) C` for behaviours relative to `U`, under (L′) for:
- the pairs `(Φ ⊎ a, v)` with `v ∈ B⊙C` or its closure;
- mirrored, the pairs `(Φ ⊎ c, v)` with `v ∈ A⊙B` or its closure.

The steps:
1. The inner closure, on both sides; mirror it with presentation invariance and the commutativity of the pre-tensor.
2. Then `orthogonal_pretensor_assoc`, relativised.

## Lemma 6.4, abstract, in 𝒰_SN
`tensorIn (limpIn C A) (limpIn D B) ⊆ limpIn (tensorIn C D) (tensorIn A B)`.
- **Reduce to tests.** The right side is `R^⊥U` with `R = (C⊙D) ⊙ (A⊙B)^⊥U`, by the inner closure and the triorthogonal.
- **What to show.** For `Φ1 ∈ C⊸A`, `Φ2 ∈ D⊸B`, `Φc ∈ C`, `Φd ∈ D` and `χ ∈ (A⊙B)^⊥U`: `O (Φ1⊎Φ2) (Φc⊎Φd⊎χ)`.
- **Membership of the tests in `U`.** `∅ ⊎ ∅` is in the pre-tensor, so each `r ∈ R` normalises: take `Φ1 = Φ2 = ∅`.
- **The main steps**, with `P1 = Φ1⊎Φc` and `P2 = Φ2⊎Φd`:
  1. Prop 5.23 (⇒) gives `ex(P1) ∈ A` and `ex(P2) ∈ B`.
  2. So their union is in `A ⊙ B`, and it is orthogonal to `χ`.
  3. Transfer back: `O (ex P1 ⊎ ex P2) χ` becomes `O (P1 ⊎ P2) χ`. Use (L) for the pair `(P2, ex P1 ⊎ χ)`, then for the pair `(P1, P2 ⊎ χ)`, with presentation between the steps.
- **Pairs used:**
  - `(P1, α)` with `α ∈ A^⊥U`;
  - `(P2, β)` with `β ∈ B^⊥U`;
  - `(P2, ex P1 ⊎ χ)`;
  - `(P1, P2 ⊎ χ)`.

## Calibration
**Non-vacuity**, if cheap: an instance where the hypotheses hold, for example from #284's `AdjunctionExample` stars.

## Step 3 note (by hand)
#284's condition needs H1′ (`RenamesSelected`), and that can fail for wild functions that instantiate output rays.

Lemma 5.2 can still hold. Take P1 = `[−c(f(X)), +e(X)] + [+c(f(a))]` against `[−e(a)]`: both sides have the one entry `[]`. The known failures are competition for a ray, as in #194.

So step 3 may need a non-competition form of Lemma 5.2 (#195-style), not #284's split.
