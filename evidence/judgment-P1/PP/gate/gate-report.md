**Report (agent PP): the gate's comparison tools are built and tested, and the E15 probe works at low cost. Nothing was built, written in a worktree or posted.**

## 1. The cumulative gate's new tools (§6 steps 5–7)

**Where.**
- Folder: `/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP/gate/`.
- Usage is in `README.md` there. The worktree path is an argument: `run_side.sh WORKTREE …`.

**What the tools do.**
- **`GateHashes.lean`:** one run reads one build and prints one line per map row: type hash, binder signature, value hash, kind and module.
  - Proofs are erased first, on both sides, in `MetaM` on the well-typed term. The comparison is therefore up to proof irrelevance.
  - The research side then applies R3 (the discharged rows' hypothesis binders), R2, R1 and R4.
  - R3 and R2 also act on the values of the three discharged definitions. So `homOfFamHom`, `famHomOfHom` and `identificationTransfer` compare equal when ported as planned, and need no declared row.
- **Value hash (step 6):** for definitions and abbreviations, it includes the auxiliary definitions under the declaration's name. This matters because Lean 4.35 compiles `factorial` as `Nat.brecOn x factorial._f`, so the top-level value alone missed a planted body change. For inductive types and structures it covers constructors, parameters, indices and field names.
- **Binder signature:** `Expr.hash` ignores binder names and binder info (the self-test confirms this). The signature is what catches an explicit argument made implicit.
- **Discharge row check (R3, step 7):** the binders removed must equal `discharges.tsv`'s list (`R3 OK` / `MISMATCH`). A statement-hypothesis binder on any other row is `R3-UNLISTED`.
- **Supporting files:**
  - `prepare.py` builds the inputs from `rename-map-v2.tsv` and `discharges.tsv`;
  - `gate_compare.py` reports TYPE, BINDERS, NAMES, VALUE, KIND, MISSING and EXTRA, and exits 1 on any undeclared failure;
  - `declared.tsv` holds the declared changes;
  - `run_side.sh` pins `LEAN_SYSROOT` to the worktree's toolchain. Without it, elan's default v4.36.0 is picked up and fails with "incompatible header".

**Tests.**
1. **Wave 1 against 3af604e.** `cum-w1` at 6516d0a (G1, G3, G4 merged on c00059e), rows G3 and G4, gives **OK 52**. All 29 G3 and 23 G4 declarations are equal in type, binders, value and kind.
   - The porters' changes to existing main declarations (the `hasVertexAt_across` alias, `nodup_map_of_injective` made canonical) are outside the map rows. Step 4 (hashes against main) covers them.
2. **Dry run of R1–R3 on all 1,566 research rows** (1,317 products, 249 obstructions): 70 `R3 OK` and 0 failures. It found two real gaps, now fixed:
   - `TermCategoryBridge.reach_all`, which the addendum added back, takes `hEvery` and `hR`. So there are **70 discharge rows (67 theorems and 3 definitions), not 69**. `discharges.tsv` is regenerated.
   - Statement propositions carry nested proofs named after themselves (`MultiCutStatement._proof_2`). These made inlined statements differ from their written-out form, which is why the tool now erases proofs.
3. **Planted mismatches.**
   - A scratch copy of the ported `PermutationCount` with three changes (`factorial 0 := 0 + 1`; a stronger hypothesis in `not_injective_sq`; `{M}` → `(M)` in `exists_injective_of_nodup`) gives **VALUE, TYPE and BINDERS, exit 1**. The control against the real module gives OK 23.
   - A scratch copy of the inputs (one binder renamed, one row deleted, one inlined proposition removed) gives **R3 MISMATCH, R3-UNLISTED and UNMAPPED**.

**Speed.** About 4 s for a wave-1 side, and about 16 s for the whole products research side.

**Map row added.** `--show` prints a planned statement after R1–R4. I added your E0 link lemma, `CategoryData.categoryLaws`, to `rename-map-v2.tsv` as a new row.

## 2. E15's cast risk: it works, at this cost

**The probe.** `e15/E15Probe.lean`, elaborated against 408998d with 0 errors. It contains:
- `abbrev FamHom δs γs := ProbeFamM.Hom (ctxOfList δs) (ctxOfList γs)`;
- K3's accessors `φ`, `t`, `typed`, kept as abbreviations or a theorem over `att`, `term`, `typed`;
- the API: id, comp, ext and the three laws;
- `fst`, `snd` and `pair` over `δs ++ δs'`, with `fst_pair`, `snd_pair` and `pair_fst_snd`.

**Where the cast is, and isn't.**
- **Not in K3's own product API.** Indices are built as `⟨k.val, bound⟩`, the bounds come from `List.length_append` and omega, and the typing from `List.getElem_append_left`/`right`: the research proofs, almost unchanged.
- **Only against `Ctx.append`.**
  - `ctxOfList (δs ++ δs') = (ctxOfList δs).append (ctxOfList δs')` holds only propositionally. `rfl` fails, which the probe checks with `fail_if_success`; the equality is proved via `bb_ctx_ext` in 14 lines.
  - The bridge's existing `bt_appendIso`, a reindexing along `List.length_append.symm`, handles it.
  - With it, `fst_appendIso` and `snd_appendIso` hold by `Hom.ext rfl rfl`. The pairing into `Ctx.append` takes about 25 lines plus four field lemmas.
  - Manageable, and it stays in the bridge.

**Statements that change: none, if K3's accessors are kept.**
- The 12 API declarations' types equal the research ones after renaming, exactly as elaborated. `typed` is equal up to proof irrelevance.
- Test statements written with K3's field names (`(comp g f).φ`, `.t`, `substX`, ext) keep their elaborated form.
- Statements with `δs[f.φ k]` differ only in the bound proof, which the gate ignores.

**What does change.**
- About 10 definitions change kind or value, all to be declared (listed, commented out, in `declared.tsv`):
  - `FamHom` (structure → abbrev);
  - `id`, `comp`, `fst`, `snd`, `pair`;
  - `famIndexDotX`, whose `where` fields become `att`/`term`;
  - `ExplicitRepresentative.tail` (anonymous constructor → `Hom.mk`);
  - `homOfFamHom` and `famHomOfHom`, which become identities;
  - `typed` (field → theorem).
- Up to 23 `cases`-style proof sites (an over-count).
- The API proofs: about 120 lines, against the research's 102.

**Correction to the addendum §3.** Its estimate (about 200 field renames; 12 + 3 statements and 2–3 definitions changing form) is superseded: there are no field renames and no statement changes.

**Your decision.** Since nothing in the statements changes, the hom-level step is cheap enough to fold into E7, with `FamHom` defined as the abbreviation from the start and no E15. I recommend that, but it changes the posted plan, so it is your call.

## Files

All under `/tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-P1/PP/`:
- `gate/`: `README.md`, `GateHashes.lean`, `run_side.sh`, `prepare.py`, `gate_compare.py`, `r4-rules.tsv`, `declared.tsv`, `work/`, `work-mut/`, `runs/` (all test outputs) and `scratch/` (the planted module and its `.olean`);
- `e15/E15Probe.lean` and `e15/E15Probe.out`;
- updated: `discharges.py` and `discharges.tsv` (70 rows), `amend.py` and `rename-map-v2.tsv` (adds `CategoryData.categoryLaws`).

## Slips

- **`git status` once:** `git -C …/cum-w1 status --porcelain=v1`. It is not on the read-only list and can refresh the worktree's index file. Its output was empty.
- **`python3 -` once:** `python3 - </dev/null`, the stdin form the brief forbids, typed by mistake into a command. Stdin was empty, so no code ran.
- **`lean` runs:** only my tools and scratch files, from my folder, against the research builds and `cum-w1` through `LEAN_PATH`/`LEAN_SYSROOT`, all read-only. One `lean -o` wrote the planted module's `.olean` into `gate/scratch/build/`, inside my folder. No lake, no builds, no branches.
- **Reads outside my folder, all read-only:**
  - the research worktrees and `cum-w1` (sources and builds);
  - your `pr1-tools` (`TypeHashes*.lean`, `cmp_hash.py`);
  - a grep of my own pre-compaction transcript for the deprecated-name list.
- **Memory index:** it was again in my context at this turn's start, injected by the harness. I opened no memory note.
- **Writes:** only in my folder. No GitHub writes, no agents, and nothing run in your checkout.
