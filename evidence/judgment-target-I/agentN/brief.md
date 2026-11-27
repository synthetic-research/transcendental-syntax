You are research agent N for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment". Its question: can context-indexed mathematical objects, their identities and their substitution laws be justified through interaction and observation, rather than presupposed by a type theory?

Milestone 1 (a literature comparison) is done. The user chose Target I, duplication and comprehension, in review 27. Your task is Target I(a): the obstruction in regime R00, stated with its exact scope. Another agent (Q) handles I(a2), the representability of products. You handle I(a1) and I(a3). Work by hand; small scripts are evidence only.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-I/agentN.

## Read first
1. The milestone 1 synthesis: /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-milestone1/synthesis.md (also #58 issuecomment-7220591379). Especially §0, §2 (O2, O5), §3.3 and Target I.
2. Agent C's report in the same folder (agentC/final-report.md): §1.8 (Vákár, AJV), §2.4 (#20's gate G1–G7), §3.5, and T2.
3. The repository, read-only and built: /root/research-worktrees/transcendental-syntax/d2-reading (main at c00059e). Read these statements yourself, including their hypotheses:
   - `defect`, `defect_eq_starSum`, `defect_nonneg`, `signTestedAt_nonneg`, `member_count`, `SignTested`, `placed` (Experiments/LocalisedStellar/DefectGrading.lean, Interpretation.lean);
   - `GNet` and `VariableClasses` (GNets.lean, VariableMembers.lean);
   - `gnetIso` (GNetStarPolycategory.lean) and `netIsoPE` (CompositionAgreement.lean);
   - `wiredCut`;
   - `RawConstellation.not_finiteClasses_of_onCycle` (TranscendentalSyntax/CyclicCovers.lean);
   - `erasedEquivalent_iff_orthogonal` (M2.9, ErasedSeparation.lean).

   Also read docs/phase-report-foundational.md: the regimes, Theorem P and PI⚓.
4. #20's requirements: `gh api repos/synthetic-research/transcendental-syntax/issues/20 --jq .body` (read-only).

## What review 27 requires (the user's words, condensed)
- Distinguish three statements:
  - (a1) the impossibility of uniformly duplicating stellar objects under R00's execution;
  - (a2) the nonexistence of a categorical product representing S(−,X) × S(−,X) (agent Q's task);
  - (a3) the nonexistence of a suitable internally generated reusable context sector. This is the actual foundational question.
- A no-go for the whole existing sector is not a no-go for every subcategory or every possible reusable sector. State the exact scope of every negative result.
- Comprehension needs a reusable context layer (copying, discarding) beside a linear layer, as in Vákár's Γ;Δ. The question is whether interaction can generate that layer internally, not whether every object is copyable.
- Copying must be coherent, not a single duplicator: coassociativity, counitality, cocommutativity, naturality under the intended reusable maps (δ_Y∘f = (f⊗f)∘δ_X), closure under repeated copying and composition, preservation of finitely many classes, and preservation of a separation theorem.

## The coordinator's refinements (verify them; do not assume them)
- **(R1) Nondegeneracy.** Trivial cartesian subcategories exist. For example, the full subcategory on one atom X, if S(X,X) = {id}, is cartesian: X is terminal and its own product. So (a3) needs a nondegeneracy clause. A candidate formulation:
  - the internal reusable sector is the category of commutative ⊗-comonoids and comonoid morphisms of the regime (Fox 1976: Comon(C) is cartesian, with ⊗ as product; Benton's LNL models split a cartesian layer from a linear one);
  - nondegeneracy means it contains an object with an atom, or two observationally distinct parallel arrows, or a base with two distinguishable generalised points (a later nonconstant family needs this).

  Examine the alternative too: subcategories with their own products, not ⊗. I will relay agent Q's results on representability.
- **(R2) Defect parity** [the coordinator's hand argument; computed for all formulas with at most 3 leaves over two atoms in S/target-I/copy_discard.py and .out].
  - Take a formula A with t tensors and p pars, so n = t + p + 1 leaves.
  - The copy placement ⊢ A^⊥, A⊗A has defect p − t − 1.
  - The discard placement ⊢ A^⊥ (the arrow A → [] with empty codomain) has defect t − p − 1.
  - These sum to −2, and sign-tested members have defect ≥ 0 (`signTestedAt_nonneg`). So no formula with an atom has both a copy arrow and a discard arrow in the sign-tested ∗-polycategory, whatever laws are asked.
  - PI⚓: Theorem P makes its members exactly MLL nets (degree 0), so the same parity applies there.
  - The par-copy A → [A, A] (⊢ A^⊥, A, A, defect p − t + 1) is allowed. But joint consumption of its two outputs needs two simultaneous cuts, which is not a ∗-polycategory composite. In R00 it is a solvable cycle, hence infinitely many classes (see S/next-phase-2/mainchecks/recombine.py).
  - Check every step. Do arrows with empty codomain exist in HomE, as sign-tested members of ⊢ A^⊥? Does the sector have any monoidal unit object? It seems not: the "units" of GNetStarPolycategory are identities, and the empty-site neutral object lives in IndexedBehaviours.
- **(R3) What a departure must relax.** From `defect_eq_starSum` (defect = Σ over stars of (leaves held − 2)), work out exactly which hypotheses must be relaxed to allow copy plus discard:
  - each leaf held once, or at most one ray per site;
  - k⊗ + 1 stars (`member_count`);
  - a conflict in every star (the colour and sign tests).

  This will define Target I(b).

## Tasks
1. **(a1) A complete hand proof of class-linearity.**
   - In a union in R00's universe (AtMostOnePartner, located, finitely many correct saturated classes), each class is the only class of a tree component. Use the cover lemma (agent M's Lemma D, and `not_finiteClasses_of_onCycle`).
   - Hence each star of an object lies in at most one class.
   - Hence no single constellation d sends every member of a sector to two separate copies up to `~E`, once the sector has two members with different star partitions.
   - Make every term precise:
     - the separate copies (a ⊎ ρa, for a relocation ρ to apart sites);
     - the sector (sign-tested members of a placement);
     - d's interface (the wired cut);
     - the equality (`~E`).
   - Say whether the statement survives padding, lone leaves (positive degree), and the PI⚓ unions where H3 is dropped. Give the term-level form too: a term copied into two stars cannot be recombined.
   - Check small cases by script.
2. **(a3)** Formulate "an internally generated reusable context sector" precisely, under both formulations of (R1). Then:
   - prove (R2) with its exact scope (regimes; objects: formulas with atoms, lists; the equality);
   - decide whether any nondegenerate reusable sector exists in R00 under either formulation;
   - state the exact scope of every no-go;
   - work out (R3).
3. **Sources.** Read Benton (*A mixed linear and non-linear logic*, CSL 1994) and Fox (*Coalgebras and cartesian categories*, 1976) if an open copy exists. Cite them as [reading] with pages, or as [secondhand] if you cannot read them.

## Report
- Labels: [hand] (with who checked it), [computed], [Lean main] (a statement you read), [reading] with pages, [secondhand], [hypothesis].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it.
- Give definitions, theorems with complete proofs, exact scope statements, what a departure must relax, open problems, and your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or the d2-reading worktree. If a `cd` fails, run nothing after it. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean formalisation. You may write scratch .lean files in your own folder and check them with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <your file>`. Never run `lake build` there.
- Python only with `-I`, from scripts in your own folder. To reuse agent M's evaluator, copy stellar.py, gnets.py and m29.py from /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/foundational/agentM into your folder first, so that nothing is written into that worktree.
- Keep downloads in separate dl-* subfolders, and never run an interpreter inside them.
- A finite check can refute a claim, not establish one. No claims of novelty.
- Work alone; do not contact other agents.