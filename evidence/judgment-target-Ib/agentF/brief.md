You are research agent F for issue #58 (programme C3) of synthetic-research/transcendental-syntax, a Lean 4 research project on Girard's transcendental syntax and Eng–Seiller stellar resolution. The phase is "From interaction to mathematical judgment".

Review 28 ordered Target I(b) as:
- B1: separation on R00's admissible reusable layer (done, agent D);
- B2: its cartesian structure (done, agent K);
- B3: relative and dependent contexts. You take one of its two routes: interaction-defined codes, and the stage-indexed witness construction. Agent E takes display maps and slices, in parallel;
- B4: PI⚓ and alternatives, only on a precise obstruction.

**The target of the whole target** is one genuinely dependent, nonconstant family with interaction-defined terms and representable comprehension, C(Δ, Γ.A) ≅ Σ_{f ∈ C(Δ,Γ)} Tm_Δ(A[f]), together with coherent substitution. Every step needs a theorem-or-counterexample exit, and must separate what interaction generates from what is supplied from outside.

Work by hand; small scripts are evidence only.

S = /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad. Your folder: S/target-Ib/agentF.

## What B1 and B2 established
Read the reports; do not assume them. They are on the read-only worktree /root/research-worktrees/transcendental-syntax/c3-judgment-evidence: evidence/judgment-target-Ib/agentD/final-report.md and agentK/final-report.md. Earlier reports are in evidence/judgment-target-I/; agentP is the identity of points.

**The setting.** R00, under hMGU. 𝐀 is the admissible ∗-polycategory, arrows up to ~ps, with units. A negative literal is Yᵢ = Xᵢ^⊥.

**Agent P.**
- Arrows act covariantly on realisers by the wired cut (`wiredCut_mem`). The action is unital exactly on admissible realisers (`comp_identity_iff`).
- Disputes against one generated test determine a member up to ~E.

**Agent D.**
- Pass/fail against universe tests separates admissible arrows exactly up to ~E (Theorem D2).
- The objects carrying commutative ⅋-comonoids are exactly the ⅋s of negative literals (Theorem D4).

**Agent K.**
- C is the category of commutative ⅋-comonoids and comonoid morphisms; A⅋B is a product in C (Theorem F).
- On negative ⅋-products, the morphisms are typed unary term maps, with M(i, i′) = {x : i = i′} ∪ {(indexTerm i′)·b(x)}. So C_neg ≃ Fam_×(M), restricted to nonempty families.
- C has no terminal object.
  - The formal C⁺ adjoins [], with no points.
  - The slices C/B have terminal object id_B.
- Some pullbacks are missing: r·x against r·(y·y).

**My earlier observation** (review 28 record, §3(4), corrected): W(Γ, A) := the admissible members of ⊢ Γ^⊥, A is the hom-profunctor of 𝐀.
- Both actions are the wired cut; associativity is `wiredCut_assoc`; units hold on admissible arrows.
- Realisers are its degenerate stage [], which is covariant only. Precomposing along an arrow into [] would be juxtaposition (MIX), which `member_count` excludes.
- In 𝐀 the empty star is a member of the empty sequent (`emptyStar_mem_sequent_nil`), but [] is not an object of the ∗-polycategory.

## Your tasks
1. **(F1) The witness construction.**
   - Verify W(Γ, A) as a functor, contravariant in Γ and covariant in A: on 𝐀, and restricted to stages in C, C⁺ or slices C/B.
   - Is W(−, A) a presheaf on C? On C⁺, with the stage []?
   - Say exactly where realisers fit.
2. **(F2) Interaction-defined families through codes.**
   - Define a family over a context Γ ∈ C by a code: a constellation or arrow K. Its fibre over a generalised point σ: Δ → Γ is defined by interaction, for example by the cut of K with σ, or by the behaviour that cut generates.
   - Define its terms by interaction, as sections or elements tested by cut.
   - Is reindexing by cut strict (`wiredCut_assoc`)?
   - Is a fibre well defined on observational classes of points (D2)?
   - Exhibit a **nonconstant** family: fibres that differ, observationally, over two distinct generalised points.
3. **(F3) The comprehension equation.**
   - First check it for constant families, with Γ.A = Γ⅋A, as a sanity check.
   - Then, for your nonconstant candidate, find an object representing Σ_{f ∈ C(Δ,Γ)} Tm_Δ(A[f]), naturally in Δ. Or give a minimal witness of non-representability: a stage Δ and a cardinality or naturality mismatch.
4. **(F4) Compare** with the display-map route. When a code family's total space is an object of C over Γ, is it a stable display map?
5. **(F5) Scope.** Say what interaction generates and what is supplied from outside: the choice of codes and fibres, the quantification over stages, and so on.

## Report
- Labels: [hand] (with who checked it), [computed] (bounds stated), [Lean main] (a statement you read), [reading] with pages, [secondhand], [hypothesis].
- Plain English, short sentences. Your final message is delivered to me (the main session); put the whole report in it.
- Give definitions, theorems with complete proofs or explicit counterexamples, exact scope, open problems, and your slips.

## Rules
- Never run any command in /root/synthetic/transcendental-syntax, the user's checkout, not even a read-only one. Start every Bash command with `cd <dir> || exit 1`, where dir is your folder, S, or /root/research-worktrees/transcendental-syntax/d2-reading (read-only; main at c00059e). You may read the c3-judgment-evidence worktree with absolute paths from your own folder, but copy anything you run into your folder. If a `cd` fails, run nothing after it. Disclose any slip.
- No edits to any worktree. No commits, pushes, GitHub comments or posts; read-only `gh api` calls are fine.
- No Lean formalisation. Scratch .lean files are allowed in your folder, checked with `cd /root/research-worktrees/transcendental-syntax/d2-reading || exit 1; lake env lean <file>`. Never run `lake build`.
- Python only with `-I`, from scripts in your own folder. Start long runs with the tool's background option.
- A finite check can refute a claim, not establish one. No claims of novelty.
- Work alone; do not contact other agents.