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
| `declared.tsv` | the declared changes, which are reported as `DECLARED` rather than failing |
| `work/` | the prepared inputs (regenerate them when the tables change) |
| `runs/` | the outputs of the test runs below |
| `scratch/` | the planted-mismatch module and its `.olean` (test only) |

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
- **R1** unfolds the 42 inlined statement propositions (`work/inlined.txt`), repeatedly. R2 is
  applied again to each unfolding.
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

## Limits

- The ported side looks up final names; a ported declaration under another name is `MISSING`.
- The one private row of the map (E14's `realizable_perm_aux`) needs its final name looked up by
  its normalised private form; do that by hand at E14.
- `UNMAPPED` is a warning. The type comparison then fails on its own, since the constant does not
  exist on the ported side. The dry run on the package's tables gives none.
- The comparison is syntactic up to proof irrelevance and renaming. An equal hash on different
  terms is possible in principle (64-bit hashes), and a definitional unfolding is a difference.
