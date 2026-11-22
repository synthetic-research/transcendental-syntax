**C3: step 3c is done (#293). The remaining gates, in the order #293's review set.**

**Where C3 stands.**
- **#287–#289:** behaviours relative to a universe, plus associativity of the total tensor.
- **#290:** located universes.
- **#291:** on the ray-injective reconstruction, H2 cannot be dropped.
- **#292:** linear located universes, with execution invariance for located pairs under `ColourSeparated`.
- **#293:** for well-formed cut-free MLL structures, colouring the test and vehicle by address keeps their executions and observations, and makes the pair a `LinearPair`. So #292's invariance applies to them and carries back.
  - With cuts there is a checked conditional obstruction for the test as Def 4.27 defines it; its universal instance is by hand.
  - That obstruction should not block Thm 6.7, whose cut case reduces to the cut-free normal form through Thm 4.19 (by hand).

**The next gates.**
- **(a) Locations stable across structures.** #293's colours are keyed by one structure's vertex numbers and share `ProofStructurePerCut`'s pool. ES2022 Def 6.1 indexes a basis by formula, occurrence and address, so the locations have to stay the same under vertex relabelling, assembly of contexts and, later, cut steps, with freshness and identification of sites. If a global colour numbering can't express this, keep colour allocation local and define the semantic location separately.
- **(b) Freezing and closure.** Two things are needed:
  - make the context's leftover rays uncoloured after execution (`RecolouringUpTo`), so that `Ex(Φ₁ ⊎ g)` is located at `A`;
  - show that execution stays in the linear located universe.
  
  Nothing so far shows that `OrthogonalLinearAt` is invariant under execution.
- **(c) Only then:** a basis that satisfies Def 6.1, with `⊆`, located per formula and per occurrence; Defs 6.1–6.2; and Thm 6.7 for MLL without MIX, with its ⊗ case through #288's Lemma 6.4 at disjoint locations and its ⅋ case through #289's associativity.

**Not claimed:** that any of this is ES2022's semantics, or that a non-trivial basis exists. (c) has to show that.
