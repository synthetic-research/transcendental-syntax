# The cumulative gate's comparison tools (steps 5–7)

These tools compare each ported declaration with its research form, as the promotion package plans
it (`rename-map-v2.tsv`, `discharges.tsv`). They read builds and write only into this folder. They
run no lake and no build, and they write nothing in any worktree.

## Files

| File | Role |
|---|---|
| `prepare.py` | turns the package's tables into the tool's inputs (`work/`) |
| `r4-rules.tsv` | R4: the G2 vocabulary (`FreeTermLifts.HasVar`/`Ground`/`Bijection` and its fields → main's) |
| `GateHashes.lean` | the meta program: one run reads one build and hashes the rows in scope |
| `run_side.sh` | runs `GateHashes.lean` against a worktree's build, read-only |
| `gate_compare.py` | compares a research run with a ported run, and reports |
| `declared.tsv` | the declared changes, which are reported as `DECLARED` rather than failing; since 2026-11-30 the cumulative table of E7, E8, E10 and E12 |
| `work/` | the prepared inputs (regenerate them when the tables change) |
| `runs/` | the outputs of the test runs below (`runs/2026-11-30/`: the reruns after R2's fix) |
| `scratch/` | the planted-mismatch module and its `.olean` (test only) |
| `r2/` | the regression for R2's erasure: test modules, inputs, `run.sh` and its outputs (test only) |

## What is compared

Each run prints one line per row: `final name, kind, type hash, binder signature, value hash,
module`.

**Proofs are erased first, on both sides.** Every subterm whose type is a proposition becomes one
placeholder. This is done in `MetaM` on the well-typed term, before any rule. Types and values are
therefore compared up to proof irrelevance. One consequence: occurrences of `hMGU` (a proof)
disappear from the hash. Its binder stays in the binder signature.

**On the research side, the plan's rules then apply:**
- **R3** applies to the rows in `discharged.tsv` only. It removes the top-level binders typed by a
  statement proposition (`work/hyps.txt`, 12 of them) once they are non-dependent. The names removed
  must equal the row's listed names, which is the **discharge row check** (report `R3 OK` or
  `R3 MISMATCH`).
  - A row outside `discharged.tsv` that has such a binder is reported `R3-UNLISTED`.
- **R2** erases the `hM` argument of `homOfFamHom` and `famHomOfHom`, and the three arguments of
  `bt_l4T`. It then removes every non-dependent binder typed by `MIffInMStatement`, at any depth.
  The erasure is positional and not idempotent (a second pass over `homOfFamHom δs γs f` erases
  `δs`), so it is applied once to each occurrence (since 2026-11-30; tests below).
- **R1** unfolds the 42 inlined statement propositions (`work/inlined.txt`), repeatedly. R2 is
  applied to each unfolded body before its arguments, which are already erased, are substituted.
  - Any of these constants left afterwards is reported `R1R2-LEFT`.
- **R4 and the renaming** use `work/renames.tsv`: the map, the resolved copies, then `r4-rules.tsv`.
  - Names are matched exactly first, then by prefix, so auxiliary constants follow their
    declaration.
  - Private names are compared without their module.
  - A research-namespace constant that the map does not list is renamed by its module's namespace
    fallback (`work/fallbacks.tsv`) and reported `UNMAPPED`.

**The hashes.**
- **Type hash:** `Expr.hash` after the steps above. `Expr.hash` ignores binder names and binder
  info; the self-test checks this.
- **Binder signature:** the top-level binders, with their names and binder info. It is what catches
  an explicit argument made implicit (`BINDERS`). A difference in names only is a note (`NAMES`).
- **Value hash** (step 6, the definitional comparison):
  - for a definition or abbreviation: its value, plus the values of the auxiliary definitions under
    its name. Lean 4.35 compiles structural recursion as `f := fun x => Nat.brecOn x f._f`, with the
    body in `f._f`.
  - for an inductive type or structure: parameters, indices, constructor types, constructor names
    and field names.
  - theorems have none.

`gate_compare.py` reports `TYPE`, `BINDERS`, `NAMES`, `VALUE`, `KIND`, `MISSING` and `EXTRA` per
row. It adds the research report's failures. It exits 1 when anything fails that `declared.tsv`
does not list.

## Usage

`WT` is a gate worktree, for example `/root/research-worktrees/transcendental-syntax/cum-w2`.
`P` is the list of PRs to check, for example `G2,E1,E0`. Run from this folder's parent with
`cd <this folder> || exit 1` first.

```sh
# 0. inputs, after any change to rename-map-v2.tsv or discharges.tsv
python3 -I gate/prepare.py rename-map-v2.tsv discharges.tsv decls.tsv main-last.tsv gate/r4-rules.tsv gate/work

# 1. the research side, per build that holds the PRs' research declarations
#    (c3-r00-products for G2, E0-E12; c3-r00-obstructions for G3, G4, E13, E14)
R=/root/research-worktrees/transcendental-syntax
bash gate/run_side.sh $R/c3-r00-products --side research --work work --tree products --prs $P \
  --import @work/modules-products.txt --out runs/wN-research.tsv --report runs/wN-research-report.tsv

# 2. the ported side, in the gate worktree (imports the three library roots by default)
bash gate/run_side.sh $WT --side ported --work work --prs $P \
  --out runs/wN-ported.tsv --report runs/wN-ported-report.tsv

# 3. the comparison (with the declared changes)
cd gate && python3 -I gate_compare.py runs/wN-research.tsv runs/wN-research-report.tsv \
  runs/wN-ported.tsv runs/wN-ported-report.tsv declared.tsv
```

**Running both trees.** When a wave's PRs span both research builds, run step 1 once per tree
(with `--tree`), then concatenate the outputs and the reports before step 3.

**Seeing a planned statement.** `--show NAME1,NAME2` (research side) writes the research form after
R1–R4 into the report as `SHOW` lines. It is the statement the porter is expected to write, as
elaborated.

**How `run_side.sh` runs the build.**
- It reads the worktree's `lean-toolchain`.
- It sets `LEAN_SYSROOT` to that toolchain. Without that, `findSysroot` finds elan's default,
  v4.36.0, whose `Init.olean` does not match.
- It sets `LEAN_PATH` to `WT/.lake/build/lib/lean`, plus `GATE_EXTRA_PATH` if that is set.
- It runs `lean --run GateHashes.lean` in this folder.

## Tests run (2026-11-28)

1. **Wave 1, against the research build at 3af604e:** `cum-w1` at 6516d0a (G1, G3, G4 merged on
   c00059e), rows G3 and G4, gives `OK 52`. All 29 G3 and 23 G4 declarations are equal in type,
   binders, value and kind (`runs/w1-compare.txt`).
2. **Dry run of R1–R3 on the research declarations themselves:** all 1,566 ported rows (1,317
   products, 249 obstructions) give 70 `R3 OK` and 0 failures (`runs/dry-*-report.tsv`). This dry
   run found two real gaps, both now fixed:
   - `TermCategoryBridge.reach_all` (added back by the addendum) takes `hEvery` and `hR`, so it is
     a 70th discharge row.
   - Statement propositions contain nested proofs (`MultiCutStatement._proof_2`), named after the
     proposition. This led to the proof erasure.
3. **Planted mismatches:**
   - `scratch/Mut/PermutationCount.lean` is a copy of the ported module with three changes:
     `factorial 0 := 0 + 1`; `not_injective_sq` with `b + 1 < a * a`; and `exists_injective_of_nodup`
     with `(M)` for `{M}`. Against it the comparison reports `VALUE`, `TYPE` and `BINDERS`, and
     exits 1 (`runs/mut-compare.txt`). The control against the real module gives `OK 23`.
   - `work-mut/` is a copy of the inputs with one discharge row's binder renamed, one row deleted
     and one inlined proposition removed. It reports `R3 MISMATCH`, `R3-UNLISTED` and `UNMAPPED`
     (`runs/mutr-research-report.tsv`).

## Tests run (2026-11-30): R2 applied once per occurrence (the review of #467)

**The fix** (deb47365, `GateHashes.lean` blob 7ea5b03 → 66afef7) changes two places:
- `researchForm` no longer erases R2's positions. Both its callers have erased them already, and a
  second pass erased the next argument of a direct `homOfFamHom` or `famHomOfHom` application. This
  is what E12's three `TYPE` and one `VALUE` failures were.
- `unfoldInlined` erases each inlined body before substituting the (already erased) arguments, not
  after. Before, an affected application in an argument was erased again once substituted.

The inputs are `work/` as prepared from `../addendum/rename-map-v2.tsv` at 82a627b4. The research
builds are `c3-r00-products` at 408998d and `c3-r00-obstructions` at 3af604e.

1. **The regression, `r2/`.** Run it as `bash r2/run.sh RESEARCH_WT PORTED_WT WORK TOOL NAME`. Its
   inputs are `rows.tsv`, `discharged.tsv`, `inlined-extra.txt` and `renames-extra.tsv`.
   - **`GateR2.Research`** has seven rows, written as the research writes them:
     - `direct`, `directBack` and `nested`: direct applications in values, one of them nested in a
       retained argument of another;
     - `directType`: direct applications in a type, as in E12's `fst_appendIso`, `indexDotX_eq` and
       `indexDotX_comp`;
     - `unfold`: applications that R1 introduces from an inlined statement's own body;
     - `subst`: applications in the arguments of an inlined statement, which R1 substitutes into its
       body;
     - `outer`: the same one level down, where an inlined body passes applications to another
       inlined statement.
   - **The retained arguments are distinguishable:** the lists `[0]` and `[1, 2]` (or `[3]` and
     `[4, 5]`), and two homs per row.
   - **`GateR2.Ported`** has the promised forms. **`GateR2.Planted`** changes one retained argument
     per row (`g` to `f`, or `b` to `a`).
   - **Results** (ported build: E9's at 51e7dd3, `runs/`), all with `R3 OK 6`:

     | tool | against `Ported` (must be `OK 7`) | against `Planted` (must fail all 7) |
     |---|---|---|
     | before the fix (7ea5b03; `orig-*`) | `OK 1, TYPE 3, VALUE 3` | `TYPE 4, VALUE 3` |
     | the `researchForm` change alone (`pfix-*`) | `OK 5, TYPE 2` (`subst`, `outer`) | `TYPE 4, VALUE 3` |
     | the fix (66afef7, this folder; `gate-*`) | **`OK 7`** | **`TYPE 4, VALUE 3`** |

   - **The `SHOW` lines of the research reports give the forms.**
     - With the fix, every application reads `homOfFamHom [0] [1, 2] f`.
     - Before it, they read `homOfFamHom [1, 2] f`, and `homOfFamHom f` in `subst`, which was
       erased three times.
     - With the `researchForm` change alone, `subst` and `outer` still read `homOfFamHom [1, 2] f`.
2. **The planted mismatches of 2026-11-28, rerun with the fix** (`runs/2026-11-30/`). The results
   are the same with the tool before the fix.
   - `scratch/Mut/PermutationCount.lean`, unchanged, compiled against E9's build, gives
     `BINDERS 1, OK 20, TYPE 1, VALUE 1` (`mut-compare.txt`), identical to `runs/mut-compare.txt`.
     The control against the real module gives `OK 23` (`g4-compare.txt`).
   - `work-mut` (PP's planted inputs; `work-mut.diff` against PP's `work/` is exactly the three
     changes) on E6, E7 and E12 gives `R3 MISMATCH`, `R3-UNLISTED` and `UNMAPPED`. The report is
     byte-identical to `runs/mutr-research-report.tsv`. The outputs differ from the old tool's only
     in E12's four rows (`mutr-research.tsv`).
3. **No other row changes** (`all-rows.txt`). The research side was run for all 1,545 rows of both
   trees with the three tools above.
   - The reports are byte-identical, and so are the outputs, except four E12 rows: the types of
     `TermCategoryBridge.fst_appendIso`, `indexDotX_eq` and `indexDotX_comp`, and the value of
     `identificationTransfer`.
   - This covers the 697 rows of E0 and E6–E11, which are the porter's 698 less the E10 row that
     82a627b4 made replaceable.
   - The `unfoldInlined` change alone changes no row.
4. **E12 at its head c1b1a19e, with the fix** (`runs/2026-11-30/e12-*`):
   - The comparison gives `DECLARED 4, OK 84, R3 OK 21`, exit 0. The four rows above are `OK`, and
     none of them is declared.
   - The declared entries cover three declarations in four entries: `TermCategoryBridge.comonoidCat`
     (value and kind), `famIndexDotX` (value) and `TermCategoryBridge.famGroundSigma` (value).
     `declared.tsv` is now the table used, with E7's, E8's and E10's rows as well.
   - The eight merged wrappers, against the discharged theorems that replace them, give `OK 8`
     (`w12-*`; the W12 rows are in `w12-rows.tsv`).

## Limits

- The ported side looks up final names; a ported declaration under another name is `MISSING`.
- The one private row of the map (E14's `realizable_perm_aux`) needs its final name looked up by
  its normalised private form; do that by hand at E14.
- `UNMAPPED` is a warning. The type comparison then fails on its own, since the constant does not
  exist on the ported side. The dry run on the package's tables gives none.
- The comparison is syntactic up to proof irrelevance and renaming. An equal hash on different
  terms is possible in principle (64-bit hashes), and a definitional unfolding is a difference.
