**C3, option 1 (chosen 2026-10-29): behaviours in an admissible universe.** This is the plan, in four steps. The universe is a proposed repair (evidence label 6), and the soundness theorems at the end are conditional (label 5).

1. **Behaviours relative to a universe** (next PR).
   - **Definitions.** For a universe `𝒰`, `A^⊥𝒰 = {Φ ∈ 𝒰 | ∀ Ψ ∈ A, Ψ ⊥ Φ}`. Behaviours relative to `𝒰` are these orthogonals, and the connectives are taken relative to `𝒰` too. With every constellation in `𝒰`, this is the printed notion.
   - **Lemmas 6.5–6.6** hold relative to `𝒰` whenever `∅ ∈ 𝒰` and every member of `𝒰` is orthogonal to `∅`. For `⊥^fin`, that is the universe `𝒰_SN` of normalising constellations, both counting classes and on sets of entries.
   - **The empty constellation everywhere.** In `𝒰_SN`, `∅` is in every orthogonal and in every behaviour. This is what removes the obstacle in the by-hand counterexample above.
     - That obstacle was an extra star that makes a diverging constellation's diagrams unsaturated.
     - In `𝒰_SN`, a member of `(A ⊙ B^⊥𝒰)^⊥𝒰` meets the test `∅ ∈ B^⊥𝒰`. So its union with each member of `A` normalises.
2. **Lemma 5.2 as the admissibility predicate** (sets of entries).
   - In `𝒰_SN`, prove Prop 5.23, the step that moves an inner closure out (`(A ⊙ W^⊥⊥)^⊥ = (A ⊙ W)^⊥`), associativity of ⊗ (Prop 5.17(2)), and Lemma 6.4.
   - Each is proved from Lemma 5.2's identity `Ex(Ex(X) ⊎ Ψ) = Ex(X ⊎ Ψ)`, for the pairs `(Φ ⊎ x, w)` that these proofs use, stated as explicit hypotheses.
   - The adjunction is that identity for `X = Φf ⊎ Φa`.
3. **Testing the predicate on located constellations.**
   - Do #284's split, H1′ and H2 give step 2's pairs when the behaviours are located (Def 4.9's addresses, Def 6.1's located behaviours)?
   - Either answer is recorded as a calibration. A counterexample there would show the universe has to be narrowed further.
4. **The interpretation and soundness.**
   - Defs 6.1–6.2, with `⊆` in Def 6.1.
   - Thm 6.7 for MLL without MIX, on sets of entries, conditional on step 2's predicate for the interpretation's behaviours.
   - Then the MIX case, through located disjointness.

**Not claimed:** that `𝒰_SN` is the sources' semantics. Thm 6.11 (completeness) and `⊥^R` are later questions.
