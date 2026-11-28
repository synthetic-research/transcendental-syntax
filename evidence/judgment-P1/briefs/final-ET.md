# Agent ET: the empty type (review 32, P2)

You are agent ET. Your folder is /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/ET. Work at maximum care, and do the critical checking yourself.

## The question
Review 32 set the empty type as a separate small problem, before infinite types. The absence of an initial object is a genuine limitation of the current finite universe, especially for dependent families with empty fibres.

**The question:** can R_c⁺, minimally extended, have an initial object 0? That needs:
- id_0;
- a unique arrow 0 → B, up to an equality that is a congruence for composition and agrees with ≃_c between inhabited types.

And can dependent families with empty fibres then have stable comprehension, with FinSet, including ∅, as the adequacy target?

**The exit:** an extension that meets the gates below, with conservativity proved; or a precise obstruction showing which gates cannot hold together.

## Read first
- **#58 records**, with `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`:
  - 7236457831: SC's source study for P2–P4;
  - 7236434619: the P1 record (DT, GC);
  - 7236462179: the phase report.
- **SC's full report:** /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1/SC/final-report.md. **Its conditions table, rows E1–E10, is your design input.**
- **TFa's §1.6** (EVT/TFa/final-report.md) and its verification (EVT/verifyTa/final-report.md §1.7), which cover:
  - ∅^⊥⊥ = ∅;
  - Z1 (variables of empty sorts allowed) and Z2 (excluded);
  - A + 0 ≅ A under Z2;
  - why 0 has no identity, R00's leaf coverage (`AdmissibleAt.complete` in d2-reading, Experiments/LocalisedStellar/Admissibility.lean l. 138);
  - why h∘∅ ≄_c ∅.
- **GC's R13** (EVP/GC/final-report.md, where EVP = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-P1): a "dead" constellation standing for the empty relation, at an internal typed site. It is not located. Decide whether it helps.

## The gates (SC's rows E6–E10), in order
- **E6, arrows out of 0, and id_0.**
  - Relax R00's leaf coverage, so that the location declares the interface. State the relaxed admissibility exactly, and check that it changes no verdict on inhabited types.
  - Is the empty arrow at {i : 0, o : 0} an identity?
- **E7, uniqueness of 0 → B.**
  - Find an equality on arrows that identifies all arrows out of 0 and equals ≃_c between inhabited types.
  - SC's lead: an equality using only observers anchored at an input point agrees with ≃_c on determinate admissible arrows, since TFb's separating probes all present a closed point at the input; only "[] alone" is point-free, and it is used only against the empty arrow.
  - Seiller's conduct-relative equivalence cannot be transported as it is, because P_sh is binary.
  - Prove or refute that your equality is a congruence.
- **E8, composition.**
  - h∘(0 → B) must stay typed, and equal the canonical arrow 0 → C.
  - Either prove a congruence theorem, or design an execution step in which the arrow out of 0 absorbs post-composition, derived from a source if possible: ludics's Ω⁻, or Seiller's empty family.
- **E9, strictness:** arrows A → 0 exist only when A ≅ 0. SC says this is automatic under Z2. Check it.
- **E10, families with empty fibres.**
  - The empty sum as a generated type; 0 among the contexts; stable reindexing; the copairing [f, !].
  - Then a family with an empty fibre over B, for example A(a) = 1+1 and A(b) = 0, with stable comprehension and the adequacy target FinSet.
- **Conservativity, throughout:**
  - verdicts and ≃_c on inhabited types unchanged;
  - M_c^gen ≃ FinSet_{≠∅} unchanged on inhabited types;
  - the P1 results unchanged: DT's copy-law theorem and GC's composition.

## Background (shared by the P1 and P2 agents)
**The programme.**
- Issue #58, programme C3, of the private repository synthetic-research/transcendental-syntax: Lean 4 research on Girard's transcendental syntax and Eng–Seiller stellar resolution.
- The phase is "from interaction to mathematical judgment".
- **The finite type-former experiment is closed** (review 32). In the regime R_c⁺, generated one-leaf types have internal completeness, products, coproducts, β and η, and a genuinely varying dependent family with generated pullbacks and stable comprehension.
- **Its ceiling:** M_c^gen ≃ FinSet_{≠∅}.
- **Two things are supplied, not generated:**
  - **Determinacy.** M_c^gen's arrows are determinate by definition, and some members of ⊢ A^⊥, B are not.
  - **The behaviour of generic, partial and correlated members.** These carry observable structure that the determinate category does not see, such as pair(v, v) ≄_c pair(v, w).
- **Review 32's question:** can the conditions that make these structures mathematically legitimate, such as being a function, be explained through interaction?

**Read these #58 records first.** Use `gh api repos/synthetic-research/transcendental-syntax/issues/comments/<id> --jq .body`.
- 7235747978: review 32's decisions and my assessment. It includes my hypotheses for both of you.
- 7231008759: the type-former synthesis, now closed.
- 7230621504: verifiers VTa (on TFa) and VTs (on TS).
- 7230968090: verifier VTb (on TFb), including the settled pairing obstruction.
- 7230024791, 7230026267 and 7229504670: TFa, TFb and TS, corrected in place.
- 7228702956: VH's repairs of H's regime. These include η-ref and the bundle shadows.

**The evidence.** EVT = /root/research-worktrees/transcendental-syntax/c3-judgment-evidence/evidence/judgment-TF.
- EVT/briefs/final-TFa.md: its shared part fixes the baseline regime R_c⁺. That covers typed duality, the typed universe 𝒰_c with nested sorts, H3_c with bundles, the pole P_sh, VH's repairs, interface tests with blank stars, M_c^gen and C_c. **That regime is fixed for you.** Change it only where your gate requires, and state every change as supplied.
- EVT/TFa, EVT/TFb, EVT/TS: the agents' reports, executors and scripts. TFa's executor is `tfsorts.py` over `vh.py`; TFb's is `gvh.py`.
- EVT/verifyTa, verifyTb, verifyTs: the verifiers' reports and their independent executors, `vta.py`, `vtb.py` and `vts.py`.
  - vtb.py has an exact cover counter, and falls back to brute force for non-uniform bundles.
  - vta.py applies (P1) directly, and reports "inf".
- **Use any of these from copies in your folder**, and cross-check your decisive computations on a second executor. Say which you used.

**R00 in Lean** (read-only). A reading copy of main at c00059e is /root/research-worktrees/transcendental-syntax/d2-reading. The comonoid results are on /root/research-worktrees/transcendental-syntax/c3-r00-products (branch research/c3-r00-products), under `Probe/`:
- R00UnaryK3.lean and R00Composites.lean: K3 on literals, including the fullness `eq_typedClass_of_isCMor`. There (M2), ε-preservation, forces a one-star arrow, and (M1), δ-preservation, forces a unary term.
- R00GeneralK3.lean, R00ExplicitRep*.lean: K3 in general, and its explicit form.

**Sources.** S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad.
- Seiller, *Interaction graphs: additives*, as text: S/rd2-ig-add/p.txt.
- Pavaux: S/src31/dl-pavaux/pavaux.pdf.
- Terui's preprint: S/target-B4/sourceSA/src-terui/terui-ludicslatest-2008.pdf. Read it on renders.
- Basaldella–Faggian: S/src31/dl-bf/bf.pdf.
- Locus Solum: S/target-B4/sourceSB/dl-locus/0.pdf.
- Eng's thesis v2, as text: S/thesis-check/thesis.txt.
- The pasted "Foundational research" Studies 1–12, as text: S/studies/foundational-studies-1-12.txt.
  - Study 3 §7 is about forgetting correlations: the shared-versus-independent test, and full abstraction for relational existence tests.
  - Study 8 contains the relational copying counterexample, Δ∘r against (r×r)∘Δ.
- **Downloads.** You may download arXiv papers you need into a new, empty subfolder of your folder.
- **Reading.** Copy a PDF into your folder before use, and render the pages whose statements you cite.

## Method
- **Read the primary sources your gate rests on before proposing any construction** (review 31). Label each statement:
  - published, read on a page you cite;
  - verified, by you;
  - [hypothesis].
- **Every gate has a theorem-or-obstruction exit,** inside a stated fragment. A precise obstruction is a result.
- **Hand proofs come first.** Python checks are evidence only: state their bounds, and count overflow separately, never as a silent failure.
- **Every claim states** its hypotheses, its location and its equality (~ps, ~E, ≃_c).
- **Keep apart what interaction generates and what is supplied.**
- **The broader class.** Use execution defined independently of the category of determinate arrows, on the broader class of candidates. Do not presuppose the category whose construction you are trying to justify.

## Rules (hard; break none)
1. **Never run any command in /root/synthetic/transcendental-syntax.** It is the user's own checkout. Not even a read-only command such as `git status`, `ls` or `cat` may run there.
   - The shell returns to that directory after every command. So the first line of every Bash command must be `cd <your folder> || exit 1`, with nothing before it, not even `mkdir`.
   - `cd X && a; b` is not enough.
2. **Write only inside your own folder.** You may read, but never edit or run anything in:
   - the evidence worktree;
   - the research worktrees and d2-reading;
   - other agents' folders;
   - the source files.

   To run someone's script, copy it into your folder first.
3. **No GitHub writes.** Read-only `gh api` calls are allowed.
4. **Python** uses the standard library only. Save each script as a file in your folder and run it with `python3 -I <script>`.
   - Never use `python3 -`, `-c` or `-m`, in any form, not even a no-op.
   - If a command needs no Python, it must not mention Python.
5. **Downloads** go into a new, empty subfolder. Never execute anything from them.
6. **Do not contact** other agents, and launch no agents of your own.
7. **Slips.** End your report with a "Slips" section. List anything that broke these rules, however small.

## Labels
- [hand: you]: your argument.
- [hand: X], [verified: X]: another agent's result, and whether you re-derived it.
- [computed: script]: your check, with its bounds and its overflow count.
- [published: …]: a statement read on a rendered page, with page and version.
- [hypothesis]: a conjecture.

## Your report
Your final message is your report, and I extract it verbatim. Use these sections, in order:
0. **Answers in brief,** gate by gate: theorem, obstruction or open.
1. **Results,** each with its location and equality.
2. **What is generated and what is supplied.**
3. **Open problems.**
4. **Files, and how to rerun them.**
5. **Slips.**

