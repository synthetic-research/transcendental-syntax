# Source study SB: completeness and reuse (Girard's Locus Solum, Basaldella–Faggian 2011, Basaldella–Terui 2010)

You are agent SB. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/sourceSB. Work at maximum care. Agent SA studies data types in ludics (Pavaux, Terui, Baelde–Doumane–Saurin) in parallel.

## Sources and focus, in order
1. **Basaldella–Faggian, *Ludics with Repetitions (Exponentials, Interactive Types and Completeness)*, LMCS 2011, arXiv:1104.0504.**
   - §5: internal completeness in the linear case. Props 5.1 and 5.3, their proofs, and how full completeness follows. Note what the "Dai" in N₁ ⊗ … ⊗ Nₙ = N₁ • … • Nₙ ∪ {Dai} is, and why it is there.
   - §10: repetitions. Props 10.8–10.9 and what non-uniform or repeated designs add.
     - How do exponentials give reuse?
     - What does internal completeness become with repetitions?
     - What is lost or changed (uniformity, separation)?
   - The introduction's account of Girard's ⊕ result, (A ∪ B)^⊥⊥ = A ∪ B "under certain conditions". Find the conditions in the primary source.
2. **Girard, *Locus Solum: From the rules of logic to the logic of rules*, MSCS 11(3) 2001, doi 10.1017/S096012950100336X.**
   - Obtain an accessible copy: Girard's own preprint or another repository.
   - Targeted sections only:
     - the daimon and its role;
     - behaviours and biorthogonality;
     - internal completeness for ⊕ and ⊗ (the theorem, its conditions, its proof);
     - separation;
     - incarnation.
   - If you cannot obtain it, say so, and use Basaldella–Faggian's and others' statements of it [secondhand].
3. **Basaldella–Terui, *On the Meaning of Logical Completeness*, LMCS 6(4) 2010, lmcs.episciences.org/1066** (open access).
   - Their completeness theorem.
   - How contraction is handled, and the role of testing.
   - How it relates to internal completeness.

## The mapping questions for R_c
1. **Reuse.** In R00, copyable ⅋-stages cannot be used jointly, and jointly usable ⊗-stages cannot be copied (O2). Ludics gets reuse from exponentials. R_c's one-leaf payload types get copying from variable sharing in payloads (N9's δ, H's δ_τ), which ludics designs lack.
   - Is variable sharing a genuine alternative to exponentials, or an encoding that hides their cost (non-uniformity, the loss of separation, or something else)?
   - What would the stellar analogue of Basaldella–Faggian's repetitions be?
2. **The daimon.** Is R_c's generic point an analogue of the daimon?
   - Compare their roles in tests, in internal completeness and in full completeness.
   - Where does the analogy break? For example: the daimon is excluded from winning designs, while the generic point is the identity's input.
3. **Internal completeness for ⊗, ⊕ and the exponentials.** Which conditions do the ludics proofs need? Separation, linearity, the shape of loci?
   - Do the corresponding conditions hold in R_c (H's typed universe, H3_c, the pole P_sh)?
4. **Full completeness from internal completeness.** In R_c, the analogue would be that every member of ⊢ A^⊥, B is a case-defined function (J1.5).
   - Does the ludics route suggest a proof strategy for generated types?
5. **Separation.** Ludics separation and its role. Compare D2 and its R_c analogue (H §1.10: ≃_c = ~Eη).
6. **Logical completeness** (Basaldella–Terui). What does "meaning" by testing give that R_c's typed observation regime lacks, or already has?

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

