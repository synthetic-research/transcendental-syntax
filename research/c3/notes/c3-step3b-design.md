**C3 step 3b: revised design, after #290.** The results below are by hand unless they name a theorem. This replaces step 3b of the [earlier design](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-6520310738).

**Two obstacles, on top of what #290 settled.**

1. **H2 cannot be dropped, even for located pairs.** Take `P = [+b, +b′] + K`, with `K = [−c, +c, +c, +e]`, and `R = [−b, −b′, −e]`, with every colour selected.
   - **`K` is stuck.** Only `K` has `c`-rays, and `n` copies have `2n` rays `+c` but `n` rays `−c`. So every diagram with `K` has a free `+c` that can be linked, and no saturated diagram contains `K`.
   - **`Ex(P ⊎ R)` is empty.** `R`'s `−e` can be linked to `K`'s `+e`, so no saturated diagram contains `R` either, and `[+b, +b′]` alone can be linked to `R`. So `P ⊥^fin R` holds.
   - **`Ex(P)` is `[+b, +b′]`.** In `Ex(P) ⊎ R` no ray `+e` is left, so the 2-cycle through `b` and `b′` is saturated, with a free `−e` on each copy of `R`'s star. Its covers have infinitely many entries, so `Ex(P) ⊥^fin R` fails.
   - **The printed premise holds.** No ray has a variable, so `P ⋒ R = ∅` on any reading of Def 3.15. So **this refutes Lemma 5.2 for `⊥^fin` on sets of entries on the library's ray-injective reconstruction**, a reading no earlier counterexample covers, and in the direction opposite to #278's, counting classes. It also refutes Lemma 5.12 for the behaviour `{R}^⊥` there. *(Corrected after #291's review: ES2022 Def 2.16 lets a ray be linked twice, so this is not a refutation of the lemma as printed, which stays open.)*
   - **It is in #290's universe.** `P` and `R` normalise and are located, and their links split, so H1′ holds. Only H2 fails. A star that cannot saturate can absorb a divergence.
2. **Execution does not leave the context's locations behind.** The ⊗ case of Thm 6.7 wants `Ex(Φ₁ ⊎ g)` to be a member of `⟦A⟧`. But `∅` is always a test, and `Ex(Φ₁ ⊎ ∅)` still has `Φ₁`'s rays at `Γ`, so it is not located at `A`. Those rays cannot link to anything located at `A`.
   - **Erasing them** can lose divergence on sets of entries, because rays free on a cycle are what make its entries differ.
   - **Making them uncoloured** ("freezing") keeps the entries in bijection and changes no link. #215's `RecolouringUpTo` is the tool. #290's `LocatedAt` constrains only coloured rays, so the frozen constellation is located at `A`.

**The proposal: a linear located universe.** On top of #290's universe, ask that each ray have at most one partner, and that there be finitely many classes. This is a further restriction (label 6). It is the shape of geometry-of-interaction models of MLL, with `⊥^fin` as acyclicity. Each hypothesis then has a source:

| Condition | Why it holds |
|---|---|
| H1′ | located rays have renaming links (#290) |
| the split | a ray with one partner is not linked both inside `P` and to `R` |
| H2 | a star's component is finite and each ray has one partner, so it saturates (#202, once the theorem is extended to at most one partner) |
| trees | finitely many classes rule out cycles (#207, #221) |
| invariance, counting classes | `rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees` |

- **The stuck star is outside it,** as `K`'s `−c` has two partners.
- **MLL tests and vehicles should be inside it** (`test_vehicle_uniquePartners`).
- **Competition cannot occur,** so #194's and #283's failures are excluded as well as #290's and the stuck star's.
- **It applies to every member,** not only to vehicles, which is what could give Lemma 6.4 at disjoint locations.
- **Colours.** The library's staged execution selects by colour, so 3b asks that a location determine its colour (`#215`/`#205` can relate that to ES2022's single colour `t`, as Lemma 4.18's proof colours by cut).

**Order of work.**
- **3b-i, a calibration:** the counterexample above, in Lean.
- **3b-ii:** the linear located universes as poles, H2 and the split from linearity, and invariance for located pairs counting classes, then on sets of entries.
- **3c:** freezing, that execution stays in the universe, and the bridge from proof-structure addresses to `Locations`.
- **Step 4:** a located Def 6.1 by execution-relocation, Defs 6.1–6.2, and Thm 6.7 for MLL without MIX.

**Not claimed:** that this is ES2022's semantics, that it is the only workable universe, or that a non-trivial located basis exists; step 4 has to show that.
