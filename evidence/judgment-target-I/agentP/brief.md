You are research agent P for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment". In review 27 the user chose Target I, duplication and comprehension, and asked for the identity of points from Target II to be investigated in parallel. That is your task. Work by hand; small scripts are evidence only.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-I/agentP.

## What review 27 asks
Investigate two internal notions of point, without committing to either:
- **(1) Generalised points:** arrows Γ → A of the sector, for varying Γ.
- **(2) Realisers:** members of a type, equipped with a dispute-based identity. This needs a new adequacy theorem.

Presheaf completion supplied externally is useful but is not a reconstruction. The strongest outcome would be a correspondence between generalised points and interaction realisers that preserves substitution and observational identity.

Keep observational identity apart from proof-relevant identity. Extending M2.9 alone does not give HoTT-like identity.

## Known
- **Points of atoms (synthesis O5).** A global point of Γ is a sign-tested member of ⊢ Γ. These exist only when the defect δ(Γ) ≥ 0 (`signTestedAt_nonneg` [Lean main]), so an atom has none.
- **Realisers of atoms** come from `oneRayBasis` = {∅, [+s], [−s]}^⊥⊥ (docs/located-linear-semantics.md). They lie outside the sign-tested sector, where M2.9 identifies `~E` with observational equivalence.
- **Typed pass/fail is degenerate:** every member of A = 𝒯^⊥ passes all of 𝒯.
- **Non-trivial type-relative identity** in the sources uses:
  - disputes (Locus Solum Ex. 5, p. 32);
  - normal forms against the partial counter-designs (LS Def 47 and Prop 16, p. 59);
  - a measurement (IG-A Def 66);
  - or tests outside the type.

  Rendered LS pages are at S/next-phase-2/agentG/ls-render/p-032.png and p-059.png.
- **Agent A's T2 (c)** [hand, unchecked]: in R01, with the dispute (the unique class of Φ ⊎ G, up to isomorphism fixing G) as the observation, dispute identity on designs is equality of the star and class partitions.
- **Agent R's T2** compares three equivalences:
  - E1: equal class counts against the type's orthogonal (total under the one-class pole);
  - E2: presentation-equivalent outputs;
  - E3: `~E`.

## Tasks
- **(P1) Generalised points.** For objects Γ and A of the sign-tested sector:
  - the arrows Γ → A, with identity `~E`, which is observational by M2.9 at each placement ⊢ Γ^⊥, A;
  - reindexing by composition (the wired cut).

  State exactly what Lean main already gives (`gnetIso`, M2.9, `orthogonal_context_iff`), and what is internal and what external.
- **(P2) Dispute identity for realisers.**
  - **Define** ≡_A for a type A. For example, ⟦A⟧ in the located semantics over `oneRayBasis`, or an R00 behaviour. Two members are equivalent when, for every test in a declared class (A's generated tests, or A^⊥), their unique classes with the test are isomorphic over the test. You may instead use presentation-equivalent outputs.
  - **Decide:**
    - (i) Is it non-trivial on realisers outside the sector, for example points of atoms?
    - (ii) Does it equal `~E` on sign-tested members?
    - (iii) Is it a congruence for the located cut (#312)?
    - (iv) Does it identify objects that differ only in non-incarnated parts (padding; R01's dead stars)? Compare LS Def 47 and Prop 16.
- **(P3) The correspondence.** Take a realiser γ of Γ and an arrow f: Γ → A.
  - Is Ex(γ ⊎ f) a realiser of A?
  - Is this well defined on identity classes, and natural under composition (reindexing)?
  - Is every realiser of A of this form for some Γ (internal completeness)?
- **(P4) Nondegeneracy, for a later nonconstant family.** Exhibit a base Γ with two observationally distinct generalised points or realisers, and check that a candidate family can distinguish them.

## Read first
- In /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-milestone1/:
  - the synthesis (synthesis.md: R5, O5, Target II);
  - agent A's report (agentA/final-report.md: T2, §3.3);
  - agent R's report (agentR/final-report.md: O6, T2, T3);
  - agent C's report (agentC/final-report.md: T1, T3, T4).
- The repository, read-only and built, at /root/research-worktrees/transcendental-syntax/d2-reading (main at c00059e):
  - docs/located-linear-semantics.md;
  - Experiments/LocalisedStellar (ErasedSeparation.lean, ErasureCongruence.lean, GNetStarPolycategory.lean);
  - the located semantics modules (grep for `oneRayBasis`, `LocatedBasis`, `cutPair`);
  - docs/phase-report-foundational.md.
- Agent M's evaluator, at /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/foundational/agentM. Copy it into your folder before use.

## Report
- Labels: [hand] (with who checked it), [computed] (bounds stated), [Lean main] (a statement you read), [reading] with pages, [hypothesis].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it.
- Give definitions, theorems with complete proofs or explicit counterexamples, exact scope, open problems, and your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or the d2-reading worktree. If a `cd` fails, run nothing after it. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean formalisation. Scratch .lean files are allowed in your folder, checked with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <file>`. Never run `lake build`.
- Python only with `-I`, from scripts in your own folder.
- A finite check can refute a claim, not establish one. No claims of novelty.
- Work alone; do not contact other agents.