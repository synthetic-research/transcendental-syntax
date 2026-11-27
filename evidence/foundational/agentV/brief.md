You are verifier V for issue #58 (programme C3) of synthetic-research/transcendental-syntax. The project formalises Girard's transcendental syntax and Eng–Seiller stellar resolution in Lean 4. You are an independent, adversarial verifier. Your task is to try to REFUTE agent S's Theorem P (the candidate called H-PI⚓), not to check whether its proof looks plausible. The user's review authorised exactly one temporary verifier, and the P_inst switch rule fires only if Theorem P survives you.

S = <session scratchpad>

## The claim
Theorem P, in regime R01 (primary) and R11 (secondary), interpretation I (Girard's literal superegos: generated tests, dogs only, no cerberi), for a sequent Γ ≠ [] and objects whose site rays carry variable payloads:
- Φ passes position-by-position instantiation iff Φ is, up to padding, the net V_π of a cut-free MLL proof π of ⊢ Γ (one binary star per axiom).
- Consequence claimed: the inhabited grades (q, δ) are exactly {(0, 0)}, and instantiation selects exactly the binary dual cells of correct MLL nets. MIX nets fail.

## Read first
1. S's full proof, the authoritative statement of the regime, the lemmas and the proofs: S/next-phase/agentS/task5-report.md. S's evidence scripts: S/next-phase/agentS/hpi_anchor*.py (evidence only).
2. Agent R's approved regime definitions (the anchored pole, choices 1–6): S/next-phase/agentR/definitions-a6f7d914.md. R's full report, with Lemma K and Lemma T′: S/next-phase/agentR/final-report-a6f7d914.md.
3. Verifier E's refutation of the earlier candidate H-PI (reference pole, where ∅ is an atomic test): S/next-phase/report-a83480d2e68ddbd71.md, with scripts in S/next-phase/agentE/. S claims that every E counterexample uses an unbalanced test, which Lemma B excludes here.
4. Girard's source, the 24 November 2026 revision (R's page numbers are its printed footers): text S/next-phase/agentB/txt/girard-wo.txt, PDF S/next-phase/agentB/dl-girard-wo/wo.pdf. Relevant: §2.2.5, Defs 3, 4, 7, 8, 9, 11, 12, superegos and dogs.
5. Optional context, the #58 notes (read-only): `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body` for 7202004798 (summary of Theorem P), 7201644126 (the H-PI⚓ candidate), 7198671844 (the four regimes) and 7201121888 (the three saturation notions).
6. The library, read-only and already built: /root/research-worktrees/transcendental-syntax/d2-reading (main at 02af312). Facts S relies on:
   - RawConstellation.not_finiteClasses_of_onCycle (TranscendentalSyntax/CyclicCovers.lean:711);
   - rayInjectiveSaturated_iff_not_linkable (TranscendentalSyntax/RayInjectiveSaturation.lean:954);
   - DiagramRayInjective (TranscendentalSyntax/DiagramAdmissibility.lean:155);
   - singleClass_of_solvedTreeBySubstitutions, member_count, empty_mem_tests_atom, adaptedTest_mem_tests, OrthogonalRootsClasses (grep for them).
   I have read the first three statements. The first two carry no AtMostOnePartner hypothesis. DiagramRayInjective is per diagram vertex and ray position, so a diagram may reuse a star. Re-check anything you rely on, including the other hypotheses (correctness, ray-injectivity, saturation) wherever S applies these facts to the unions that break H3.

## The pole, fixed before verification
The review flagged an ambiguity in my summary: "exactly one anchored class" could be read as allowing extra classes without ⚓. That wording was mine. The intended pole is the strict one, as S's report §1 and agent R's approved definitions state it:
- **In the interpretation, where H3 holds:** D ⊥ G iff Anc(D ⊎ G). That means the union lies in 𝒰 (bounded support, located, finitely many classes, AtMostOnePartner) and has exactly one correct saturated class in all. That class's residual contains ⚓ and no site ray; padding may remain. On padding-free objects this is the library's OrthogonalRootsClasses.
- **In the instantiation unions, where H3 is dropped:** Pass(Φ, G) iff U = Φ ⊎ π_v(G) has bounded support, finitely many classes and exactly one class in all, and that class's residual contains ⚓ and no site ray. A second class, with or without ⚓, means failure.
- **Classes** are the library's: ray-injective correct saturated diagrams up to isomorphism. Saturation is static (no linkable free port), with no special rule for reuse.

If some step of S's proof in fact needs a different pole, or silently uses the weak reading, report it. Say exactly where MIX nets, and objects with grouped stars (one star holding several axiom pairs), fail.

## Obligations
For each, try counterexamples first.
1. **Balance** (Lemmas 0, 0′, B and B4, Lemma G). For arbitrary formula shapes, every generated test of Γ and of Γ[v] must:
   - hold each leaf exactly once, with the test sign;
   - have no internal links, no plain-only stars, and a regular petiole;
   - have as its star partition a switching partition.

   Every design must hold each leaf once, with s = k⊗ + 1. Also check:
   - Lemma 0 and Lemma 0′ (the atomic tests are exactly Wu and Wg) against Girard's definitions and R's choices;
   - the ⅋ case and the sequent case;
   - whether "H3 enters through Lemma 0" is enough;
   - that every switching is realised by some test, which Lemma D needs.
2. **Relabelling** (L1). The claim is a bijection between the correct diagrams with at least one edge of U and of U′ = split_v(Φ) ⊎ G. Check it in both directions, for:
   - links: exactly two partners per Φ-ray, no Φ–Φ links, no G–G links;
   - sides;
   - correctness: the substitution transfer through dot(m_d, ·);
   - static saturation: free ports are linkable on both sides;
   - multiplicity: class counts equal, isomorphism classes preserved, each Φ-star used at most twice (once per side).

   Check that single-vertex diagrams are never saturated, and that nothing else falls outside the bijection.
3. **Multiple variables** (L2). Every star carrying two or more variables must fail some test. Check:
   - cases (a) to (c), especially (c)'s exchange of ports: is the result ray-injective, correct and saturated? Is it really not isomorphic to S(K), automorphisms included?
   - stars with three or more variables;
   - stars that repeat a variable at several leaves.
4. **Atomic typing.** Each surviving binary cell must be a dual pair (one +, one −) of the same atom, for local reasons and not merely by global charge balance. Check:
   - Lemma T: are the typed tests (i·c at positive leaves, j·Z at negative ones) in 𝔗, and do they have the same dependency graph as the generic tests?
   - the per-atom charge q_i = p_i − m_i = 0 from the grade computation;
   - that together these exclude (+,+) pairs, (−,−) pairs and pairs across two atoms.
5. **Realisability** (soundness). Every V_π must pass every required test: every v, and every G ∈ 𝔗(Γ[v]), typed payloads included, not only the generic tests. Check split_v(V_π) = V_{π[v]}, and the Danos–Regnier tree argument with arbitrary payloads.
6. **The rest:**
   - Lemma S (singleton stars die), Lemma A, Lemma G, Lemma D with sequentialisation, and "up to padding";
   - the grade computation (L3 and t(v));
   - where Γ ≠ [] and variable payloads are used;
   - whether every E counterexample is really excluded;
   - whether any step differs in R11 (secondary: R01 is now the primary regime).

## Method and report
- Work by hand. Small scripts are allowed as evidence, in your own folder S/next-phase/agentV/. A finite check can refute a claim but cannot establish one.
- Try small sequents first, for example ⊢ X, X^⊥; ⊢ X⅋X^⊥; ⊢ X⊗Y, X^⊥, Y^⊥; ⊢ X, X^⊥, X, X^⊥; and mixed tensors and pars.
- For each obligation, give one verdict:
  - **Verified**: the full argument checked by hand;
  - **Gap**: the exact missing step, with a repair if you can give one;
  - **Refuted**: an explicit counterexample, checked by hand.
- **Bottom line:** does Theorem P hold as stated in R01? If not, give the strongest correct statement you can prove.
- Label claims [hand], [computed], [Lean main] or [reading]. Write plain English, in short sentences. Your final message is delivered to me (the main session). Put the whole report in it.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or the d2-reading worktree. If a `cd` fails, run nothing after it. Disclose any slip in your report.
- No edits to any worktree. No commits, pushes, GitHub comments or posts. Read-only `gh api` calls are fine.
- No Lean formalisation. You may write scratch .lean files in your own folder and check a library statement with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <your file>`. Never run `lake build` there.
- Work alone. Do not contact agent S or other agents.
