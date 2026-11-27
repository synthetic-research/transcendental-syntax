You are research agent B for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment". In review 27 the user chose Target I, duplication and comprehension. The order is: I(a), the obstruction in regime R00 (agents N and Q are working on it), then I(b), the least departure from R00 that supplies coherent copying and discarding.

Your task is **preparation for I(b) from the sources only**. Do not run the experiment. The user asked that Girard's first-order example become a calibration case for I(b), and that Hughes's unification nets be read before executing it.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-I/agentB.

## Context
- **(1) Defect parity** [the coordinator's hand argument; computed for formulas with at most 3 leaves]. In the sign-tested sector, and among PI⚓'s members (which by Theorem P are exactly MLL nets), no formula with an atom has both a copy arrow A → A⊗A and a discard arrow A → []. Their defects are p − t − 1 and t − p − 1, which sum to −2.
- **(2)** So I(b) cannot make MLL formulas reusable. It needs new reusable objects, of the exponential kind, or a different indexing layer. Any mechanism must relax a hypothesis of `defect_eq_starSum` (defect = Σ over stars of (leaves held − 2)):
  - each leaf held once, or at most one ray per site;
  - k⊗ + 1 stars;
  - a conflict in every star.
- **(3)** In R00 a term copied into two stars and recombined in a third makes a solvable cycle, hence infinitely many classes (S/next-phase-2/mainchecks/recombine.py).
- **(4)** The candidate mechanisms for I(b):
  - **(i) PI⚓-style designated reuse.** H3 is dropped for designated stars, as in PI⚓'s instantiation unions (docs/phase-report-foundational.md in the read-only worktree).
  - **(ii) Addressed copies,** as in TS I §5 (copies p_A(t·u)), with a pole counting classes *up to re-addressing symmetry*. The coordinator's hypothesis: this separates the harmless infinity (which copy is used) from the fatal one (unfolding a cycle). Compare AJM's ! with copy indices and the reindexing equivalence ≈, and thin concurrent games with symmetry (Clairambault and coauthors).
  - **(iii) Coherence annotations on the uses of rays** (Seiller's habilitation, PDF p. 183).
  - **(iv) Non-uniform tests** (Basaldella–Faggian).
- **(5) The structure required (the user's list):**
  - coherent copying and discarding: coassociativity, counitality, cocommutativity;
  - naturality under the intended reusable maps;
  - closure under repeated copying and composition;
  - preservation of finitely many classes;
  - preservation of a separation theorem.

## Read (with pages)
- **Hughes, *Unification nets: canonical proof net quantifiers*,** LICS 2018, arXiv 1802.03224. In particular:
  - how existential witnesses are replaced by unification;
  - the correctness criterion for MLL1 nets;
  - cut elimination;
  - why Girard's MLL1 nets are not canonical.
- **Girard, TS III §5** (pp. 13–18): the ∀β/∃β cut, relays, moulds, and the example σ = β⊗β (p. 17). Say exactly what is duplicated and how. Texts:
  - S/next-phase/agentB/txt/trsy3.txt;
  - the PDF at S/next-phase/agentB (find it);
  - renders at S/next-phase-2/agentG/ts3-render.

  Agent G's report (/root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-milestone1/agentG/final-report.md, T2 and §5) has a preliminary decoding of the greyscale colours.
- **Girard's exponentials:** TS I §5 (copies, hidden conclusions), TS II §4, ヲ §§2.2.4, 2.4.2 and 4.3. Texts trsy1.txt, trsy2.txt and girard-wo.txt in S/next-phase/agentB/txt.
- **AJM** (arXiv 1311.6125): the exponential, copy indices and ≈. Agent A downloaded it: S/next-phase-2/agentA/dl-ajm-pcf.
- **If openly available:**
  - Clairambault–Forest, *The cartesian closed bicategory of thin spans of groupoids* (arXiv 2301.11860);
  - Castellan–Clairambault–Winskel on symmetry;
  - Benton's LNL (CSL 1994).

## Produce
1. **Girard's example as a stellar computation** in the localised model's terms (sites, rays, colours, payloads), ready to execute:
   - the expected outcome under R00;
   - what changes under mechanisms (i) and (ii).

   Fill the calibration table (duplication, execution, finiteness, identity, composition) with predictions, each marked [hypothesis].
2. **For each mechanism (i)–(iv):**
   - a precise definition sketch in the localised model;
   - which hypothesis of `defect_eq_starSum` it relaxes;
   - how the comonoid laws and naturality would be stated;
   - the first falsifier to test.
3. **Hughes's contribution:** what it changes for a stellar treatment of first-order witnesses (duplicating explicit witnesses against representing dependencies by unification).

## Report
- Labels: [reading] with pages, [secondhand: via X], [hand] (yours, unchecked), [hypothesis], [analogy].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it, with your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or /root/research-worktrees/transcendental-syntax/d2-reading (read-only; main at c00059e). If a `cd` fails, run nothing after it. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean. Python only with `-I`, from scripts in your own folder.
- Put downloads in separate dl-* subfolders, and never run an interpreter inside them. Do not retry a refused URL.
- No claims of novelty. Work alone; do not contact other agents.