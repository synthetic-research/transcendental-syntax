# Source study SA: data types in ludics (Pavaux 2017, Terui 2011, Baelde–Doumane–Saurin 2015)

You are agent SA. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/sourceSA. Work at maximum care. Agent SB studies completeness and reuse (Locus Solum, Basaldella–Faggian, Basaldella–Terui) in parallel.

## Sources and focus, in order
1. **Pavaux, *Inductive and Functional Types in Ludics*, arXiv:1707.08925.** Use the arXiv version, which corrects the CSL 2017 version (footnote 4, p. 11).
   - The setting: designs, behaviours, incarnation, regularity, purity, simplicity.
   - Def 7, the connectives, and Thm 8, internal completeness for the connectives. Thm 8 is Terui's, so find where Pavaux takes it from, and what its proof needs.
   - The data patterns and their interpretation.
   - Thm 30, internal completeness for infinite unions, and its proof, including where regularity and simplicity are used.
   - Lemma 32, Props 33–34 and the basis results (Lemma 37, Prop 38), with the correction.
   - The functional types and the type-safety results, in outline.
2. **Terui, *Computational Ludics*, TCS 412(20) 2011, doi 10.1016/j.tcs.2010.12.026.**
   - Try to obtain an accessible copy: an author or institutional preprint, an earlier version under another title, or a repository copy.
   - If you find one, audit §4: the behaviour constructors, internal completeness (Theorem 4.14), and the material data designs (Lemmas 4.17–4.18, ‖D^⊥⊥‖ = D, with their hypotheses).
   - If you cannot, say so, and record what Pavaux and other sources say about these results [secondhand].
3. **Baelde–Doumane–Saurin, *Least and Greatest Fixed Points in Ludics*, CSL 2015, doi 10.4230/LIPIcs.CSL.2015.549.** Fixed points, and how they compare with Pavaux's construction.
4. **Optional:** Clairambault, *Strong functors and interleaving fixpoints in game semantics*, RAIRO-ITA 47(1) 2013, on numdam. Only for the universal properties of recursive types.

## The mapping questions for R_c
1. **Formation.** Ludics builds ⊕ and ⊗ from tagged unary actions and a binary action, at loci. R_c's case types are biorthogonals of constructor bases in payloads.
   - What is the precise stellar analogue of ι₁⟨M⟩ ∪ ι₂⟨N⟩, and of •⟨M, N⟩?
   - Must it be at sites (subloci), or can it be in payloads?
2. **Internal completeness.** Does Thm 8's form transfer? For example, B ⊕ E's members = inl(T_B) ∪ inr(T_E) ∪ {generic point}, and B × B's = pair(T_B, T_B) ∪ {v}.
   - What plays the daimon? Test review 31's hypothesis that it is the generic point, and say where the analogy breaks.
3. **Incarnation and material designs.** What is the stellar analogue of |B|, and of Terui's material data designs? Ground points, minimal members, or something else?
4. **Inductive types.** Does Thm 30's union theorem, with Prop 34's construction from the daimon, have an R_c analogue?
   - Compare H's N, the union over split depths (H §1.7), and say which hypotheses (simplicity, regularity, inclusion of incarnations) are needed in stellar terms.
5. **Elimination and β/η.** How does ludics eliminate ⊕ and ⊗, through the counter-behaviours and the linear map?
   - Do the β- and η-laws appear as theorems there?
   - Compare R_c: β by execution, η by η-ref.
6. **Functional types and type safety.** What fails for higher-order functional types in Pavaux? Is there an R_c analogue to watch for?

## Background
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- Its current question: can mathematical types and their constructors emerge from interaction, rather than being supplied beforehand?

**Review 31** (#58 issuecomment-7227813329) makes primary-source study central to this phase. It also makes internal completeness a gate for generated types. Read that record first; its §2 records my checks of the cited statements, and its §3 my hypotheses for you to test.

**The stellar regime you map onto** is R_c, from B4, an experimental semantics. Read, in this order:
- #58 issuecomment-7227551312: the B4 synthesis;
- #58 issuecomment-7227703178: review 30, the next experiment's plan (one-leaf type formers);
- EV/agentH/final-report.md: R_c's definitions (§1.2), the types as biorthogonals of constructor bases (§1.7), η-ref (§1.8) and the D2 analogue (§1.10);
- EV/agentJ/final-report.md: classification, comprehension and the obstructions (O4)–(O6).

Here EV = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-B4. Read #58 comments with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.

**R00**, the base model, is the localised stellar model in `Experiments/LocalisedStellar`; a read-only copy at main c00059e is in /root/research-worktrees/transcendental-syntax/d2-reading. Its key facts for you:
- (O2): copyable ⅋-stages cannot be used jointly, and jointly usable ⊗-stages cannot be copied;
- N9: negative literals are commutative ⅋-comonoids, through variable sharing.

**Copies already downloaded.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- S/src31/dl-pavaux/pavaux.pdf: Pavaux, arXiv:1707.08925.
- S/src31/dl-bf/bf.pdf: Basaldella–Faggian, arXiv:1104.0504.
- Copy them into your folder before use. Download anything else into a new subfolder of your folder.
- Terui's preprint link (https://www.kurims.kyoto-u.ac.jp/~terui/cludics.pdf) returned 404.

## Method (review 31)
- **Read the original definitions, statements and proofs.** Audit the key proofs step by step. Say where a proof is complete, where it relies on earlier results (name them), and where you find a gap.
- **Check every statement you rely on against a rendered page.** Text extraction drops superscripts such as ⊥ and ⊥⊥ and symbols such as ✠.
  - Render with `pdftoppm -f P -l P -r 150 -png <pdf> <prefix>` into your folder, and read the PNG with the Read tool.
  - Give the page number and the version for every source claim.
- **Prefer corrected versions.** For example, Pavaux's arXiv footnote 4 corrects the CSL version.
- **Keep apart:** published theorems [source], deductions you verified [verified: you], and new conjectures [hypothesis].
- **Then map onto R_c, for each result:**
  - what the stellar analogue would be;
  - whether it already holds in R_c (cite H's or J's result), fails (give the reason or an example), or is open;
  - what the next experiment's gates should ask for: formation, internal completeness, elimination, equational adequacy, reusability and dependency.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read, but never edit or run anything in:
   - the evidence worktree;
   - d2-reading;
   - the scratchpad source files listed above.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **Python**, if you need it, uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>`. Never use `python3 -` with a heredoc, and never use `-c`.
5. **Downloads** are untrusted data. Put each one into a new, empty subfolder, read it with tools (pdftotext, pdftoppm, Read), and never execute anything from it.
6. **Do not contact** other agents.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections, in order:
0. **Answers in brief.**
1. **Per source:** what it proves, with exact statements (number, page, version) and your audit of the key proofs.
2. **The mapping onto R_c:** a table, then details.
3. **What the next experiment's gates should require,** with candidate stellar theorem statements.
4. **Disagreements** with review 31, with my record of it, or with H's and J's reports, if any.
5. **Open questions.**
6. **Files**, including your renders.
7. **Slips.**

