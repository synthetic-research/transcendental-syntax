**C3 checkpoint after #286 (2026-10-29): what blocks soundness and completeness, and the options**

**Checked in Lean.** All of it is on the ray-injective reconstruction. Results on sets of entries are under `hMGU`; the others count classes up to isomorphism.
- **#282, #283:** ES2022 Thms 5.20–5.21 and the adjunction (Cor 5.22) fail as printed. Thesis §69.46 fails too, in its class-counting readings and under the repository's reading of §64.7.
- **#284:** the adjunction holds on sets of entries under a sufficient condition based on recolouring: `SplitsLinks`, H1′, H2, the objective fragment and op-closed selections. That condition is not shown necessary.
- **#285:** the connectives on behaviours.
  - `Disjoint` is stronger than the printed Def 5.14.
  - `tensor_comm` is proved for presentation-invariant relations.
  - Associativity of ⊗ is not proved.
- **#286 (open, CI green):** ES2022 Lemmas 6.5–6.6 (thesis §§70.15–70.16) fail as printed, both counting classes and on sets of entries. The sources state them for `⊥^fin`, which §6.1 (§70.12) fixes, and the same statements read with `⊥^1` fail too. ES2022 Defs 5.10–5.11 make `∅^⊥`, the set of all constellations, a behaviour, so Lemma 6.6 would say every constellation normalises.
  - Counting classes, the counterexample is #278's `U`.
  - On sets of entries it is `V = [+c, −c, Y]`. Its loop's covers have pairwise different entries, and the uncoloured ray `Y` can't be linked, so the divergence survives every union `X ⊎ V`.
  - In each reading, the orthogonal of `{U}` (or `{V}`) is a behaviour with no member. In particular it does not contain the empty constellation, which Lemma 6.5's proof picks.

**By hand, not in Lean.**
- **Lemma 6.6 also fails for behaviours whose orthogonal is not empty.** Take Φ = `[+b(X), −b(X), +e(X)]` and Φ′ = `[−e(Y), +e(f(Y))]`.
  - On its own, Φ has infinitely many classes and entries: the covers of its loop, whose free rays `+e` it cannot link.
  - In Φ ⊎ Φ′, every correct diagram has a free port that can be linked. A diagram with m copies of Φ and n of Φ′ has m + n rays `+e` but only n rays `−e`. When m = 0, linking every `e` ray closes a cycle `Y = f^n(Y)`, which has no solution.
  - So `Ex(Φ ⊎ Φ′)` is empty, and Φ ⊥^fin Φ′ in both readings. The behaviour `{Φ′}^⊥` contains Φ, and its orthogonal contains Φ′.
  - The step that fails is the proof's "such diagrams cannot be extended with stars of Φ′": Φ′ makes Φ's diagrams unsaturated. So assuming `A^⊥ ≠ ∅` does not repair Lemma 6.6.
- **Def 6.1's `=` and repeated copies.** For symmetric pairs, or for A = B with t = u, the `=` forces every member to contain infinitely many copies of the relocation star (`A + φ + φ = A`).
  - Def 2.6 allows countable constellations, and on sets of entries the copies share their entries, so this is not shown degenerate.
  - The axiom case of Thm 6.7 uses only `⊆`: it needs Φ^ax ⊎ Φ₂ ∈ Ω(…). Every basis for `=` is also a basis for `⊆`.

**What each part of C3 needs.**
- **Thm 6.7 for MLL without MIX** does not use Lemmas 6.5–6.6.
  - The axiom case needs Def 6.1, and `⊆` is enough.
  - The ⊗ case needs Lemma 6.4. It argues through Prop 5.23, Cor 5.22, Thm 5.21 and Lemma 5.2 for arbitrary members of the behaviours, not only for translations of proofs. This is where #284's hypotheses would have to hold.
  - The ⅋ case is definitional.
  - The cut case goes through Thm 4.19, which holds on sets of entries (#214).
- **Thm 6.7's MIX case and Lemma 6.8**, and so completeness (Thm 6.11), use Lemma 6.6: they need the members of the interpreting behaviours to normalise.

**Options.**
1. **An admissible universe (recommended).** Relativise orthogonality to a universe 𝒰 of admissible constellations: A^⊥ = {Φ ∈ 𝒰 | ∀ Φ′ ∈ A, Φ ⊥ Φ′}.
   - If every member of 𝒰 normalises, Lemma 6.6 holds in 𝒰 trivially, and Lemma 6.5's proof works, with ∅ ∈ 𝒰.
   - The research question is whether a located 𝒰, using Def 4.9's addresses and Def 6.1's located behaviours, makes #284's hypotheses hold for the triples that Lemma 6.4 uses.
   - First PR: behaviours relative to 𝒰; #285's connectives ported; Lemmas 6.5–6.6 in 𝒰; and what Lemma 6.4 needs, stated as an explicit admissibility predicate. Then test that predicate on MLL-located constellations.
   - The result would be a conditional soundness theorem on sets of entries (evidence label 5), with its conditions named.
2. **Follow the printed text to the end.** Calibrate the remaining printed steps (Def 6.1's `=`; Prop 5.23 and Lemma 6.4 for arbitrary members), then close C3 as refuted as printed, with a list of repairs. The cost is bounded, but there is no positive theorem.
3. **Pause C3** and take B1.5's positive half (#247) or A5 instead.
