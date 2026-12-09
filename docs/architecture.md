# Architecture: the libraries by mathematical theory

*Superseded on 9 December 2026 by [the reconstruction design](reconstruction.md), which rebuilds the library instead of moving its modules. The migration below stopped before its first move, and its checks (the unit map, the unit DAG, the layering exceptions, the declaration moves and the module roles) were retired with the move of the certified unifier into `TranscendentalSyntax/Terms/`. This document is kept as a record.*

This is the contract for organising the Lean libraries by mathematical theory. It was adopted at step S0, on 8 December 2026, from agent PAR's draft ([#58, record 7522825138](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522825138)) as the user's review corrected it; the decisions are recorded on #58 ([record 7523049666](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7523049666)). S0 moves no module. It states the target, records every module's place in [`module-units.tsv`](module-units.tsv), and has CI check every import against the target from now on. Counts are for `main` at `2824cf53`.

On 8 December 2026 the user approved the three points this contract first proposed ([#58, record 7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140)): the dependency table of §3; scoped terms and equations, with the hypothesis `hMGU`, staying in Unification, provided genuinely diagram-specific constructions remain in Stellar (§5); and moves rewriting references and docstrings by script (§7).

## 1. Three dimensions

Each module has three properties. They are independent, and each is recorded in one place.

- **Unit: what the module is about.** Its mathematical theory, judged by content. The path records it: `TranscendentalSyntax/<Unit>/…` or `Calibration/<Unit>/…`. Until a module moves, [`module-units.tsv`](module-units.tsv) records its target directory; after the move, its row stays and must agree with the path. The map is retired once the paths express every unit.
- **Maturity: how settled it is.** The library records it. `TranscendentalSyntax` and `Calibration` are established: the first holds coherent definitions and established results, the second the tests of the sources' definitions and claims. `Experiments` is experimental: provisional definitions and hypotheses under investigation. The roles of [`module-roles.tsv`](module-roles.tsv) follow the library, as defined below.
- **Provenance: where the mathematics comes from.** Published, reconstructed, repaired or original. §2 of the [blueprint](module-ownership-blueprint.md) records it, row by row, for published, reconstructed and repaired claims; original mathematics is the rest. Whether to add a provenance column, to the map or elsewhere, is a question left for the user.

None of the three determines another. Original mathematics can be established, and it belongs to whichever unit its content does. `Experiments` describes epistemic maturity, not authorship. This revises two earlier rules:
- Roles, and with them libraries, were assigned by relation to the sources, which is why the models went to Experiments as role X. Now the library records maturity, and provenance is separate.
- Promotions ported the essential closure of chosen theorems. Now an established model theory moves whole (§6).

**The roles, from S0.** This contract defines the four roles of [`module-roles.tsv`](module-roles.tsv) by maturity, and these definitions replace those of the blueprint's §1, which assigned them by relation to the sources:
- **P, public theory:** a main-library module that the root imports, the bridge excepted (§5). It holds established definitions and the results that other results cite, whether they read the sources or are original.
- **S, supporting lemma:** a main-library module that exists to prove the results of P modules.
- **C, calibration:** a module of `Calibration`, testing the sources' definitions and claims.
- **X, experimental:** a module of `Experiments`: provisional definitions and hypotheses under investigation, whatever their provenance.

The transition changes no assignment at S0. Each module keeps the role it was given before, which already names its library, as CI checks. The first assignments that only the new definitions allow are those of the first model theory promoted to `Models/` (§6), whose modules become P and S although the sources do not define them.

## 2. The units

**Mathematics** (15 modules). Generic mathematics, whose statements mention no star, constellation or formula.
- *Finite* (6): index bijections and finite position inventories, permutation counting, and the Coxeter presentation of the symmetric group.
- *Graphs* (9): locally coloured graphs and the Local Yeo theorem, Kotzig's unique-matching theorem, and the counting principle of `ConflictPreservation`.

More generic content sits in other units' modules, such as finite multigraphs and their walks, list and coding lemmas, `DartChain` and `Conn`. It comes here through the declaration moves of §9.

**Unification** (36). First-order terms with polarised colours, and their unification.
- Terms: the term part of `Syntax` (ES2022 Defs 2.1–2.2), term variables and free-term lifts.
- Occurrence-scoped terms and equations (§5).
- Principal unifiers and their composition (App. A), equation reduction, and the scoped unification modules.
- MGU existence for nullary signatures, and for finite families from single-equation MGUs, the hypothesis `hMGU`.
- Order independence (Thm A.6).

`Certified/` holds the certified family (§5).

**ProofTheory** (31). MLL proof theory, stating nothing stellar.
- *ProofNets* (19): formulas, proof-structures, switchings, the sequent translation, sequentialisation and cut normal forms.
- *CellNets* (12): cell nets, o-derivations and proof identity.

It is independent of Unification, Stellar and Behaviours, so the logical objects used to establish stellar adequacy are defined without stellar resolution.

**Stellar** (93). Stellar resolution: ES2022 §§2–3, and the thesis's chapters on diagrams and contraction.
- *Constellations* (4): stars up to renaming, presentations, disjoint union and duality.
- *Diagrams* (19): dependency graphs, diagrams and admissibility, saturation, correctness, acyclicity, codes and gluing.
- *Actualisation* (5): actualisation, the objective fragment and joint observations.
- *Contraction* (30): fusion and contraction steps, residual edges, the thesis's update (§49.33), and contraction down to the actualisation (Thm 2.25).
- *Execution* (35): execution (Def 2.27), its entries and classes, idempotence, unions, link paths, cyclic covers and exact constellations. The `PartialExecution*` modules belong here, since imports between them and execution run both ways.

**Behaviours** (13). Orthogonality and the types built from it, ES2022 §5. Orthogonality (Def 5.1); behaviours and their multiplicative connectives (Defs 5.10–5.18), absolute and relative to a universe; the adjunction (Cor 5.22); shared variables (Def 3.15); located behaviours, and linear located universes with the trefoil.

**Logic** (89). MLL interpreted in stellar resolution.
- *Tests* (24): ES2022 §§4–5. Vehicles and tests, cut elimination by execution (Thm 4.19), the stellar correctness criterion (Thm 4.31), sequent tests and certifiability.
- *Located* (56): #58 C3's located semantics, a reconstruction of ES2022 §6. Located bases, soundness and completeness, cut and composition.
- *Partitions* (9): partition orthogonality and Theorem W.

**Models** (empty). Established model theories, each in `Models/<Model>/` (§6).

Sub-directories inside a unit are for navigation only, and their order is not checked.

## 3. Dependencies

| Unit | Direct prerequisites |
| --- | --- |
| `Mathematics` | none |
| `Unification` | `Mathematics` |
| `ProofTheory` | `Mathematics` |
| `Stellar` | `Unification` |
| `Behaviours` | `Stellar` |
| `Logic` | `Behaviours`, `ProofTheory` |
| `Models` | `Logic` |

A module may import the modules of its own unit, and of every unit reached from it through the table. Unification and ProofTheory are independent: neither reaches the other, neither Stellar nor Behaviours reaches ProofTheory, and the two meet in Logic. The table is `UNIT_PREREQUISITES` in [`check_import_boundary.py`](../.github/scripts/check_import_boundary.py), and CI checks that the two agree. The table is the coordinator's reading of the review's figure, which was lost; the user approved it on 8 December 2026 ([#58, record 7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140)).

The libraries:
- **`TranscendentalSyntax`** follows the table.
- **`Calibration`** follows it too. A calibration in `Calibration/<U>/` may import main-library modules and calibrations of the units that U may import. The main library imports no calibration.
- **`Experiments`** may import the main library, outside the certified family, and Calibration. Neither of them imports Experiments. Its modules are `deferred` in the map, and their imports are not checked against the table.
- **`Papers`**, a library added in step P0, restates the paper's results as theorems proved by library declarations. It owns no mathematics: a module that supports the paper keeps its unit. It may import the main library and Calibration, and nothing imports it. The LaTeX sources go in `tex/`, which cannot collide with `Papers/` on a case-insensitive file system.

**The check.** `check_import_boundary.py` reads the imports of every module, moved or not. It takes each module's unit from the map, and requires a module whose path lies in a unit directory to have that unit there. An import against the table fails, unless [`layering-exceptions.tsv`](layering-exceptions.tsv) lists it. A listed import that no longer breaks the table also fails. On a pull request, the ratchet compares the list with the base's: every exception must be the image of one of the base's under the PR's module map (§8), so the list only shrinks. The check fails if the map, the exceptions file, the roles file or this contract is missing. The existing boundaries stay: the quarantine (§5), and each library's reachability from its root.

**The 29 exceptions.** They are the imports that broke the table at S0, all inside the main library: Unification into Stellar 9, ProofTheory into Logic 7, Stellar into Logic 5, Stellar into Behaviours 3, Behaviours into Logic 2, Mathematics into ProofTheory 2, and Mathematics into Logic 1. PAR's analysis traces each to development order: a declaration that belongs to a lower unit sits in the later module that first needed it, and none is a lower theory depending on a higher one.

## 4. Calibrations

- **Placement.** A calibration goes in the least unit allowed to import every unit it reaches, through its main-library imports and through the calibrations it imports. Under the table, any set of units has one least unit that may import them all, so the placement is unique. The map puts 94 calibrations in Logic, 47 in Stellar, 10 in Behaviours, 2 in Unification and 1 in ProofTheory.
- **Subject.** What a calibration calibrates is kept apart from where it sits. The map's `subject` column names the main-library modules its docstring names, or else `claim: ` and the source claim it tests.
- **Calibrations above their subject.** Eleven calibrations sit above their subject, because they use ES2022's proof-structure tests as fixtures: nine calibrate Behaviours modules and two Stellar modules. Their subjects name those modules.

## 5. The certified family

The certified binary unifier and its bridge are unification by content.
- **The generic part** goes to `Unification/Certified/`: the bridge's five `BinaryUnifier*` modules, with FiniteModel's 18 modules in `Unification/Certified/FiniteModel/`. `FiniteModel` is a temporary name, kept during the migration to avoid churn. It describes the history of the implementation, not its role, and is not part of the architecture.
- **The stellar corollaries** go to Stellar. They discharge the unification hypotheses of stellar theorems. `BinaryUnifierCorrespondence` imports `ContractionStep`, `ContractionSequence` and `Execution` for them, three of the 29 exceptions. By PAR's measurement, once the nine Unification exceptions are gone, the family depends on Unification and Mathematics only, instead of 73 modules, 41 of them stellar.
- **Scoped equations.** `ScopedTerm σ ι`, `ScopedEquation σ V` and the hypothesis `hMGU` are parametric in the scope type: they are unification after renaming apart, so they stay in Unification. What is stellar is their instantiation at diagram occurrences, `DiagramOver.underlyingEquation` and `DiagramOver.equationsSolvable`, which move to Stellar. The user approved this placement on one condition: genuinely diagram-specific constructions, such as these two, remain in Stellar. The approval is [#58, record 7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140), and the condition is quoted in [#589, comment 7527881844](https://github.com/synthetic-research/transcendental-syntax/pull/589#issuecomment-7527881844).
- **The quarantine** stays during the migration. FiniteModel imports only FiniteModel, only the bridge imports both it and the rest of the main library, and CI builds the bridge separately. Step M2 rewrites the checker's paths for it. Whether the quarantine is still needed is reconsidered separately.

## 6. The models

`CaseTyped` and `LocalisedStellar` stay in `Experiments` for now, deferred in the map. Both sit above Logic: LocalisedStellar imports Logic, and CaseTyped imports LocalisedStellar.

When a model theory is established, it moves whole into `TranscendentalSyntax/Models/<Model>/`. Its definitions and results move together, not declaration by declaration, so that no definition is duplicated across libraries.

## 7. References

- **Exact resolution, as now.** A module token in the blueprint's §2 names a module exactly: [`check_blueprint_ledger.py`](../.github/scripts/check_blueprint_ledger.py) reads it as a module name, or as one after a library prefix (`TranscendentalSyntax.`, `Calibration.`, `Experiments.`). There is no suffix matching. A token that names modules in two libraries fails the check, so an ambiguous reference is never resolved by preferring one library to another. No token names two modules at S0.
- **Moves rewrite references.** Each move PR rewrites, by script, the §2 tokens and the docstring mentions of the modules it moves: `Syntax` becomes `Unification.Syntax`. This costs about 270 lines of §2 across the steps, and keeps ambiguity impossible.
- **Dated records** keep the names they were written with, as for renames: the blueprint's §5 batch records, and dated notes elsewhere.

## 8. The migration invariant

A move must preserve the mathematics, not only compile. CI checks this on every pull request, from the diff between its base and its head ([`migration.yaml`](../.github/workflows/migration.yaml)).

**Modes.** [`migration_check.py`](../.github/scripts/migration_check.py) decides the mode from the two trees: from the rows a PR adds to [`declaration-moves.tsv`](declaration-moves.tsv), and otherwise from their `.lean` files.
- **Pure migration:** the PR renames a `.lean` file, as git's rename detection finds it at 75% similarity, or it both deletes a `.lean` file and adds another, which may be a rename that git missed. The module map must pass the five checks below, and the ratchet applies under the map.
- **Ordinary development:** no rename, and not both a deletion and an addition. The ratchet applies with the identity map. No inventory comparison gates the PR, so new modules with their rows in the map, and mathematical changes that discharge exceptions, pass.
- **Declaration moves:** the PR moves declarations between files that stay in place, and adds a row for each to [`declaration-moves.tsv`](declaration-moves.tsv). The list's header is `declaration<TAB>from<TAB>to`, and each row gives a declaration's full name, as the inventory prints it, the module it leaves and the module it enters. The list is cumulative: in every mode, a PR fails if it deletes the list, removes or changes a row, or writes a line that is not a row. A PR that adds rows is in this mode whatever else it does, and the rows it adds are its moves. It passes only if:
  1. **Files.** It renames and deletes no `.lean` file, and every `.lean` file it adds is a module that one of its moves enters: file moves and declaration moves go in separate PRs. A pure migration cannot move declarations either: its comparison fails on any change of module.
  2. **Rows.** Each move leaves a module of the base for another module of the head, and no declaration is listed twice. Each row names a declaration of its own of the module it leaves: a constant whose declaration range lies in no other constant's range, never one that Lean generated for a declaration. A private declaration may be written with or without its prefix `_private.<from>.0.`.
  3. **Identity.** Only the moves that `migration_check.py` validated reach `DeclarationInventory.lean`. On the base side, `--moves` carries each listed declaration into the module it enters with every constant it owns: the constants whose chain of parents, as the inventory's `parent` column records it from the environment, ends at the declaration. They are its constructors and projections, the constants inside its declaration range (derived instances, `where` clauses, a notation's macros), the constants named under it in its module (`match_`, `_proof_`, `rec` and the like), and the constants that Lean realises from these. Their names are renamed as a pure move of the module would rename them, private, auxiliary and macro-scoped names alike, and so are the literal names in types and values that name one of them. No other constant is renamed.
  4. **Preservation.** `compare_declaration_inventories.py --moves` compares the base's inventory, so taken, with the head's, taken with `--realised`, with no allowed difference: every column, the parent and origin columns included, except the modules of a realised constant, and a shared auxiliary that one side lacks if the other has its twin (below). A declaration moved without a row shows as a change of modules, or, if private, as a removed and an added name; a listed declaration that stays shows as the reverse change; and any other change to a moved declaration, as a change of its type, value, attributes or another column.

  **Realised constants.** Lean realises an equation lemma, a matcher's equations and splitter, `congr_simp` and the like in each module that needs one, so their modules follow the code that uses them, and change when it moves, even if their parent stays. The name of a privately realised one, `_private.<module>.0.…`, writes the module that realised it, and the values of other realised constants use that name. So both inventories of a declaration move write such a constant, if its realised ancestors end at a public parent, as `_private.«*».0.…`, and join its realisations into one row, which must agree in every column but the modules. Of the columns the inventory records, the mode lets through exactly these differences: the modules of a realised constant, and the module in the name of a privately realised one.

  **Shared auxiliaries.** Lean reuses an auxiliary theorem (`_proof_<n>`, `_simp_<n>`) within a module for any later proof of its statement, whatever the proof, and a matcher (`match_<n>`) or a sparse case split (`_sparseCasesOn_<n>`) for an identical one. So a move changes which of two such auxiliaries a declaration uses, and which exist: a declaration that moves into a module after one with the same auxiliary uses that one, and one that stays gets its own when the declaration whose auxiliary it used moves away. Only the auxiliaries that Lean generates count as shared: they have no declaration range. A declaration written under such a name has one (origin `declaration` or `range`), and is compared by its name like any other. Both inventories of a declaration move therefore hash these shared auxiliaries, and the constants realised from them, by content: a theorem by its universe parameters and statement, a definition by its value too, binder names aside. A shared auxiliary's type column is that key, `shared:<key>`, and a type or value that uses one hashes the key in place of its name. The comparison accepts a shared auxiliary that one side lacks if the other side has one with the same kind, key, axioms, reducibility and attributes, its twin, and the report lists each with its twin. Lean numbers a declaration's auxiliaries as it creates them, so when one is shared away, the next takes its number: a name that is a shared auxiliary on both sides, with different keys, counts as one that each side lacks. So the mode lets through which of several auxiliaries with one key a declaration uses, and which of them exist, and for an auxiliary theorem a different proof of the same statement: that is what Lean's reuse does. Every declaration's axioms are still compared, so a move that gives a declaration an auxiliary theorem with other axioms fails. At `b4439b06`, the library has 20,799 shared auxiliaries; the realisations of every anonymised constant agree, and the library's inventory under an empty list equals the one taken with `--realised`.

  **What it lets through, and what fails.** The ratchet applies with the identity map. No source check applies, so the mode lets through every change that the inventory does not record (see below): other attributes, docstrings, notations and macros beyond their constants, compiled code and other environment extensions, in the moved text as anywhere else. It fails a move that changes a declaration's axioms through a shared auxiliary (above), and one after which a shared auxiliary on one side has no twin on the other, as when Lean realised a shared matcher's equations on one side only. A constant with no range and no parent (an orphan) is never carried by a move. At `b4439b06` there are 3: two auxiliary proofs, which are shared, and `PSigma.casesOn._arg_pusher` in `FiniteModel.RecursiveUnification`, which is not, and which nothing uses: a move after which Lean generates it in another module fails.

  **Its evidence** adds the moves, as `declaration-moves.tsv`, to the report, the ratchet's output, both inventories and their comparison. The local procedure is the one below with three changes: `--realised` for the head's inventory, `--moves OUT/declaration-moves.tsv` instead of `--map OUT/module-map.tsv` for the base's, and `--moves` for the comparison:

      lake env lean --run .github/scripts/DeclarationInventory.lean --realised > OUT/head.tsv
      lake env lean --run HEAD/.github/scripts/DeclarationInventory.lean --moves OUT/declaration-moves.tsv > OUT/base.tsv
      python3 HEAD/.github/scripts/compare_declaration_inventories.py --moves OUT/base.tsv OUT/head.tsv

**The module map.** The map pairs each renamed library module with its new name. The user approved deriving it from git's rename detection, on one condition: git only proposes a correspondence, and the checks are the authority. The decision is quoted in [#589, comment 7527881844](https://github.com/synthetic-research/transcendental-syntax/pull/589#issuecomment-7527881844). A pure migration passes only if:
1. **Completeness.** Every deleted `.lean` file is paired with an added one, and every added one with a deleted one. A relocation that git did not detect fails, and a pure migration adds and deletes nothing else.
2. **Uniqueness.** No file is a candidate for two pairings, and git's pairs are exactly the candidates. A candidate is a deleted and an added file whose similarity, as git estimates it, reaches 75%; the check computes git's estimate for every such pair. Where git would pick one of two near-identical candidates, the check fails instead. Near-identical files therefore move in separate PRs. At `2824cf53`, no two library files are candidates for each other.
3. **Permitted changes.** The source check: every changed `.lean` file equals its base version, or its rename source, once import lines are dropped and the map is applied to module names. A moved module's name may be rewritten into its image's, in full (`TranscendentalSyntax.Syntax`), without its library (`Syntax`) or as a path (`TranscendentalSyntax/Syntax.lean`); nothing else may change. A wrong pairing fails here.
4. **Identity.** Only the validated map reaches [`DeclarationInventory.lean`](../.github/scripts/DeclarationInventory.lean). On the base side, it renames each moved module inside the names that embed it: private names `_private.<module>.0.…`, auxiliary names `_aux_<module>___…`, and names with macro scopes, both as constant names and as literal names in types and values. No module is erased, so distinct private and auxiliary declarations stay distinct. The inventory fails if the map is not injective, if a renaming would be ambiguous, or if two constants would get one name.
5. **Preservation.** [`compare_declaration_inventories.py`](../.github/scripts/compare_declaration_inventories.py) then compares the base's inventory, under the map, with the head's, with no allowed difference. Rows are matched by exact name, and every difference fails: a declaration added or removed, or a change of modules, kind, type, value, axioms, reducibility or attributes.

**The ratchet.** [`check_import_boundary.py`](../.github/scripts/check_import_boundary.py), given the base, requires every exception of the head to be the image under the map of an exception of the base. A new prohibited import that comes with a matching exception fails, and so does swapping one exception for another. A change to the DAG stays an ordinary reviewed diff; if it creates a break, the exception the break needs is new, and the ratchet rejects it. A base without any S0 metadata predates the ratchet, which then reports that and passes, so that the S0 PR itself can land.

**The evidence.** Every run uploads the artifact `migration-evidence`, also when a check fails: the commits, the report of `migration_check.py` with the renames git proposed and their similarity, the validated map, the ratchet's output and, for a pure migration or a declaration move, both inventories and their comparison. A declaration move's evidence also has its moves, and its local procedure differs from the one below in three commands (see its item under **Modes**). GitHub keeps artifacts for the repository's retention period; the recorded commits let anyone take the inventories again. Before pushing, the author can run the same steps on two checkouts, where BASE, HEAD and OUT are absolute paths. The first four commands run in HEAD, the rest in BASE:

    python3 .github/scripts/migration_check.py BASE HEAD OUT
    python3 .github/scripts/check_import_boundary.py . --base BASE --map OUT/module-map.tsv
    lake build $(lake env lean --run .github/scripts/DeclarationInventory.lean --modules)
    lake env lean --run .github/scripts/DeclarationInventory.lean > OUT/head.tsv

    lake build $(lake env lean --run HEAD/.github/scripts/DeclarationInventory.lean --modules)
    lake env lean --run HEAD/.github/scripts/DeclarationInventory.lean --map OUT/module-map.tsv > OUT/base.tsv
    python3 HEAD/.github/scripts/compare_declaration_inventories.py OUT/base.tsv OUT/head.tsv

Each inventory takes one to three minutes after the build.

**What the checks do not cover.** The inventory is not a complete equivalence check.
- For every constant it records its modules, kind, type hash (binder names included), value hash, axioms, reducibility (the attribute, and the kernel's hints for a definition), and whether it is an instance or a simp lemma. For a declaration move, it also records which constant Lean generated a constant from, and how (its parent and origin), and it keys shared auxiliaries by their content.
- It records no other attribute (such as `@[ext]`), no compiled code nor the attributes that steer it (such as `@[implemented_by]`), no notation, macro or parser beyond the constants that declare them, and no other environment extension.
- The value hash is Lean's own `Expr.hash`, of 32 bits, and ignores binder names; the type hash has 64 bits. A change escapes only through a collision.
- The source check covers the syntax of a pure move: no `.lean` file changes but for import lines and module names. Since the text is the same, so are the attributes, notations and compiled code it declares, but only as far as the same text elaborates alike under the new imports. Where imports change what elaboration does, the inventory sees it in types, values, reducibility and the two attributes, and nothing sees the rest.
- The source check permits a moved module's name wherever its spelling appears, code included; the inventory catches any effect on declarations.
- A declaration move has no source check. Only the inventory checks it, so a change that the inventory does not record (the second bullet's) passes, in the moved text as anywhere else in the PR. The review must look for such changes.
- Files other than `.lean` files, such as the map, the roles file and the documentation, are reviewed diffs. `check_import_boundary.py` checks them against the head, and the ratchet checks the exceptions against the base.

**What a move PR contains.**
- The moved files, with their names unchanged, and their import lines.
- The module names in the map, the roles file and the exceptions file.
- The references of §7.
- The CI constants that name the moved paths.

Nothing else: no renames, no statement changes, no proof simplifications and no unrelated changes. A move onto a path that another file leaves in the same PR looks to git like a change in place, and fails the source check; such moves go in two PRs.

**What a declaration move PR contains.**
- The moved declarations, in the modules they enter, and the import lines that follow them.
- A row in `declaration-moves.tsv` for each moved declaration.
- For each new module that a move enters: its docstring, and its rows in the roles file, the units file, the blueprint's §4 and the root.
- The references to the moved declarations' modules: the blueprint's §2 tokens and docstring mentions.

Nothing else, as for a file move.

**Renames** of declarations go in separate PRs. CI does not gate them on the inventory, since they rename no file: their author compares the inventories by hand, with an allow-file that lists exactly what they change, and records the result in the PR.

## 9. The steps

1. **S0.** This contract, the map, the checks and the inventory. It moves nothing.
2. **M1 Mathematics** (15 modules), the pilot.
3. **M2 Unification** (36), with `Certified/`, the quarantine's new paths and 2 calibrations.
4. **M3 Stellar** (93), with 47 calibrations.
5. **M4 Behaviours** (13), with 10 calibrations.
6. **M5 ProofTheory** (31), with 1 calibration.
7. **M6 Logic** (89), with 94 calibrations.

Each step moves the calibrations placed in its unit.

The declaration moves that remove the 29 exceptions come next. Each is its own PR, which deletes the lines of the exceptions it removes. They follow the moves of both units involved, so that new modules land in their final directories. CI checks each in its mode for declaration moves (§8), from the rows it adds to `docs/declaration-moves.tsv`.

P0, the `Papers` library, can come at any time; later moves edit its imports. The models are deferred (§6), and the twelve top-level experiments stay where they are.

## 10. Two tracks

The paper and the migration proceed in parallel, and neither waits for the other. The paper's track runs from source fidelity and novelty, through the compositionality mechanism and a positive theorem or an obstruction, to the manuscript and its formal correspondence. It needs no step of the migration: moves keep every public declaration's full name.
