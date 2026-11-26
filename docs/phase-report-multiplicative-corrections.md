# The multiplicative phase report: corrections and strengthenings

*26 November 2026. Part of #58 (C3). These are corrections to [the multiplicative phase report](phase-report-multiplicative.md), found during the next phase's first milestone. The report itself is unchanged; this note cites it section by section. Labels are as in the report (§1.8). The milestone's results are recorded in issuecomment-7197397598 on #58, and the written arguments behind the strengthenings in issuecomment-7197822935.*

## 1. Corrections

1. **"Exact basis" is this repository's term, not RST's.** It appears in §4.4, in §9.4's row "MIX by axiom fusion", in §11.7, in §12.2's Polymorphism row and in §12.6.
   - **Meaning.** An exact basis is one with ⟦X^⊥⟧_B = ⟦X⟧_B^⊥ for every atom X. This is the condition of RST's Rem 89 (p. 14) and Rem 90 (p. 15) [reading]. `docs/rst-theorem-z.md` §2 introduces the term.
   - **RST's own requirement.** RST's Def 57 (p. 12) asks only for the inclusion ⟦X^⊥⟧_B ⊆ ⟦X⟧_B^⊥ [reading].
   - **Which bases are exact.** Basis 1 is approximable but not exact. The orientation bases B_c and B⟨⅋⟩ are exact [hand].
   - **How to read the report.** Read "RST's exact bases" as "the bases satisfying RST's Rem 89 condition, which we call exact".
2. **P_basis must name its class of bases** (§11.7, §12.2, §12.4).
   - **The derived profile.** The profile {q = 0, δ even} is derived for RST's conflict sector: members of ⟦Γ⟧_1 that lie in ⟦Γ⟧_{B_c} for every orientation c (`docs/rst-theorem-z.md` §7) [derived].
   - **What its necessity uses.** Its necessity direction uses basis 1, which is not exact. For "every exact basis" alone, no grade theorem exists.
   - **The plan's P_basis rule stays open.** §12.4's trigger names an exact-basis observation.
     - The prediction for exact bases alone, grades exactly {q = 0, δ even}, remains Open: no grade theorem exists for that class.
     - The conflict sector (basis 1 with every orientation basis) is a separate benchmark, with a derived profile.
     - Replacing the rule's class by the conflict sector would need a named, revised switch rule. This note makes no such change.
   - **A degenerate case of RST's definitions** [hand].
     - The empty atomic assignment meets the two literal conditions of Def 57, since ∅ is biorthogonally closed in the universe of nets of all arities.
     - But Def 49 uses the arity #A (Rem 45), which is not determined for ∅, and ∅^⊥ contains nets of different arities. So interpreting compound formulas needs a convention for degenerate types.
     - Under the convention that assigns arities by formula, the empty basis makes ⟦Γ⟧ empty for every non-empty Γ: ∅ ≻ ∅ = ∅, because its test domain is non-empty; ∅ ∥ ∅ = ∅; and the connectives' generators are empty. Then the premises "for all bases" of Thm 85's first bullet and of Thm 88 (p. 14) hold for no net, and those statements are vacuous.
     - Without such a convention, the printed definition is under-specified there.
     - RST's completeness arguments use the named non-degenerate bases 1 and B⟨⅋⟩ (Rem 86–87).
3. **The existential clause in §11.7's hypothesis does not single out fused daimons.**
   - RST's orthogonality asks for some reduction to ✠₀ (Def 42 and its footnote 8, p. 10).
   - That clause is needed already for the binary daimon ✠₂ against B⟨⅋⟩'s tests: ✠₂ :: (✠⅋ ∥ ✠⊗′) has a successful reduction and reductions that get stuck [computed: an exhaustive enumeration of RST's rules (Fig. 3–4), on single instances].
   - §11.7's explanation, that the existential choice lets ✠₄ treat its pairs one after the other, stays a [hypothesis]. But the existential clause alone does not distinguish fused daimons.
4. **What blocks TS I's mechanism in the model is H3 together with the location discipline, not H4** (§7.2, §11.6).
   - **H4 admits sub-addressed payloads.** Its ray form `LocatedRay` (`LocalisedStellar.Core`) allows any plain payload at a site, so payloads such as `l·x` are within its letter. Sub-addressing payloads is ES2022's own convention for addresses (Def 4.9, p. 34) [reading].
   - **The location discipline excludes the interaction at sub-sites, not the payloads.** Only the atom leaves of a formula are sites (`formulaSites`, `LocatedOneClassSoundness`); this is P3 and H2. So the internal positions of a compound formula are not sites, and the interaction at sub-sites that TS I's mechanism needs is excluded. Sub-addressed payloads themselves are not.
   - **H3 excludes star reuse.** In the model, each ray is a fixed port with at most one partner, and stars are not reused. This differs from one partner per port occurrence in a model whose stars are reused and whose diagrams are unfolded into copies, as in TS I and in the reuse regime studied in the first milestone.
   - **The source of star reuse in TS I** is §2.3, p. 8: "Since diagrams may reuse stars" [reading].
5. **The plan's pole "connected unicyclic" is not IG's single-cycle condition** (§12.2's Pole row). The report does not claim it is, but the plan had left the question open.
   - **The genus formula.** For permutation projects, z(στ) = c + β₁ − 2g [hand; computed]. This is the hypermap genus formula of A. Jacques (C. R. Acad. Sci. Paris 267, 1968), as cited by Cori and Hetyei (arXiv 1306.4628v2, p. 2). So z(στ) = 1 means c = 1 and β₁ = 2g. §9.2's IG row agrees.
   - **The condition is order-sensitive,** not a function of G(P, Q). With τ = (0 1)(2 3), σ = (0 1 2 3) and σ′ = (0 2 1 3) have the same G(P, Q), but give z = 3 and z = 1 [computed; checked by hand].
6. **The pole decides MIX in the model's own source line and in phase semantics.** This affects §8.3's row O1 and §9.4's rows "MIX by disconnection", "Exchange" and "Atomic weakening".
   - **ES2022** [reading]. Def 5.1 (p. 44) defines ⊥fin (|Ex| < ∞), ⊥1 and ⊥R. ⊥fin gives a fully complete model of MLL+MIX, while ⊥1 and ⊥R give MLL (p. 45; Thms 6.7, 6.11, 6.12, 6.14). Cor 4.32 (p. 43) relates acyclicity and connectedness to the finiteness and size of the execution.
   - **ES2020** [reading]. Its strong-normalisation orthogonality (Def 58) gives MLL+MIX (Thms 73, 75).
   - So the forest and tree poles already appear in the model's own source line.
   - **Phase semantics.** MIX is valid iff ⊥·⊥ ⊆ ⊥, and weakening is valid iff ⊥ is an ideal [hand]. The sources are Girard, *Linear logic: its syntax and semantics*, §2.1, and Curien, arXiv cs/0501035, §5. In the model, by contrast, atomic weakening comes from lone occurrences and the local test, not from the pole.
   - **IG's regimes, with pages** [reading]:
     - "στ is one cycle" is GoI1, with m ≡ 1 and the pole {1}: IG-A (arXiv 1205.6557v5), Thm 147, p. 59, where the pole is printed "R − {1}", a slip. The light-edge form is IG-M (arXiv 1205.6558v1), p. 13.
     - "MIX holds with wagers ≥ 0" is IG-M Prop 28 (p. 15).
     - "Fails for proper behaviours" is IG-A Prop 74 (p. 29).
   - **Exchange.** In noncommutative settings, the pole or the observation decides exchange (Ruet, LIENS-97-14, Def 3, p. 6) [reading].
7. **§10 lacks the sources that presuppose binarity.**
   - For consistency: TS II, App. A.2 (p. 14), and TS III, §4.3 (p. 12) [reading].
   - For completeness: ES2020 Def 72 (p. 18) and ES2022 Def 6.9 (p. 56), where a "proof-like" constellation consists of binary stars only; Eng §69.27 (p. 328) [reading].
   - The report's Theorem E derives binarity at degree 0, where these sources presuppose it.
8. **O4's analogy with Ludics' incarnation needs one qualification** (§8.3).
   - Incarnation is typed and contravariant. Equal incarnation in G means equal disputes against every test of G^⊥ (Girard, *Locus Solum*, §3.2.2, pp. 31–32, Ex. 5) [reading].
   - `~E` erases a fixed syntactic class, the plain rays, with no reference to a behaviour.
9. **§11.5's reading for binary links can carry the label [reading; hand].** A reconstruction of TS I's X/X diagram (p. 12) shows that it reuses the identity star at `l·x` and `r·x`.
10. **§13.5 is superseded, within access limits.** The next phase's survey consulted:
    - phase semantics;
    - Fleury–Retoré, through secondary statements (Nguyễn, arXiv 1901.10247v4, Thm 2.14);
    - cyclic and planar proof nets, mostly through secondary sources;
    - Ludics' incarnation.

    Fleury–Retoré 1994, Danos–Regnier 1989 and Melliès 2004 remain unread.

## 2. Strengthenings

These are results of the next phase's first milestone, recorded on #58, and are [hand] unless marked. They strengthen statements of the report without contradicting them.

1. **O4: `~E` is complete on the sign-tested sector.**
   - **Statement.** Fix a nonempty apart placement Θ, and let L = `placedSites Θ`. Two sign-tested members of Θ are `~E`-equivalent iff every T in `𝒰ᵒ_L` is orthogonal to both or to neither.
   - **Evidence.** [hand; computed: every pair of distinct G-nets on sequents of at most 5 leaves, 370,284 pairs, was separated.]
   - **Scope.** Beyond this sector, completeness stays open.
   - **Proof record:** issuecomment-7197822935 (M2.9).
2. **O5: switchings and witness partitions give the same verdicts for acyclic poles.**
   - **Statement.** For every partition P of the leaves, G(P, Q) is acyclic for every switching partition Q iff it is acyclic for every witness partition Q.
   - **Evidence.** [hand, a direct combinatorial proof; computed up to 7 leaves.]
   - **What it adds.** This gives the switching/witness half of O5 a proof independent of sequentialisation and Theorem W, and extends it from trees to forests.
   - **The cyclic poles.** For the three cyclic poles studied (connected unicyclic, total cycle rank one, cycle rank at most one), the two families differ. Nothing is claimed for other cyclic observations.
   - **Proof record:** issuecomment-7197822935 (T3).
3. **§11.6: the model realises neither mechanism.** This is now stated as impossibility theorems, each relative to a stated class.
   - **P_inst** is refuted for the class: members unchanged, unions in the linear base, tests position by position.
   - **P_basis** is refuted for the class: the linear base kept, members unchanged, any family of one-site bases under which the binary identity survives, and one-class-tree unions.
   - **Scope.** Both are open beyond these classes. The proofs constrain membership, bases and the pole as well as H3, so they do not extend to every system with the one-partner rule.
   - **Proof records:** issuecomment-7197822935 (C1, C2).
