# Architecture: the libraries by mathematical theory

This is the contract for organising the Lean libraries by mathematical theory. It was adopted at step S0, on 8 December 2026, from agent PAR's draft ([#58, record 7522825138](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522825138)) as the user's review corrected it; the decisions are recorded on #58 ([record 7523049666](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7523049666)). S0 moves no module. It states the target, records every module's place in [`module-units.tsv`](module-units.tsv), and has CI check every import against the target from now on. Counts are for `main` at `2824cf53`.

On 8 December 2026 the user approved the three points this contract first proposed ([#58, record 7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140)): the dependency table of §3; scoped terms and equations, with the hypothesis `hMGU`, staying in Unification, provided genuinely diagram-specific constructions remain in Stellar (§5); and moves rewriting references and docstrings by script (§7).

## 1. Three dimensions

Each module has three properties. They are independent, and each is recorded in one place.

- **Unit: what the module is about.** Its mathematical theory, judged by content. The path records it: `TranscendentalSyntax/<Unit>/…` or `Calibration/<Unit>/…`. Until a module moves, [`module-units.tsv`](module-units.tsv) records its target directory. The map is retired once the paths express every unit.
- **Maturity: how settled it is.** The library records it. `TranscendentalSyntax` and `Calibration` are established: the first holds coherent definitions and established results, the second the tests of the sources' definitions and claims. `Experiments` is experimental: provisional definitions and hypotheses under investigation. The roles of [`module-roles.tsv`](module-roles.tsv) (P and S in the main library, C in Calibration, X in Experiments) follow the library and do not change at S0.
- **Provenance: where the mathematics comes from.** Published, reconstructed, repaired or original. §2 of the [blueprint](module-ownership-blueprint.md) records it, row by row, for published, reconstructed and repaired claims; original mathematics is the rest. Whether to add a provenance column, to the map or elsewhere, is a question left for the user.

None of the three determines another. Original mathematics can be established, and it belongs to whichever unit its content does. `Experiments` describes epistemic maturity, not authorship. This revises two earlier rules:
- Roles, and with them libraries, were assigned by relation to the sources, which is why the models went to Experiments as role X. Now the library records maturity, and provenance is separate.
- Promotions ported the essential closure of chosen theorems. Now an established model theory moves whole (§6).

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

**The check.** `check_import_boundary.py` reads the imports of every module, moved or not. It takes each module's unit from the map, and requires a module whose path lies in a unit directory to have that unit there. An import against the table fails, unless [`layering-exceptions.tsv`](layering-exceptions.tsv) lists it. A listed import that no longer breaks the table also fails, so the list only shrinks. The existing boundaries stay: the quarantine (§5), and each library's reachability from its root.

**The 29 exceptions.** They are the imports that broke the table at S0, all inside the main library: Unification into Stellar 9, ProofTheory into Logic 7, Stellar into Logic 5, Stellar into Behaviours 3, Behaviours into Logic 2, Mathematics into ProofTheory 2, and Mathematics into Logic 1. PAR's analysis traces each to development order: a declaration that belongs to a lower unit sits in the later module that first needed it, and none is a lower theory depending on a higher one.

## 4. Calibrations

- **Placement.** A calibration goes in the least unit allowed to import every unit it reaches, through its main-library imports and through the calibrations it imports. Under the table, any set of units has one least unit that may import them all, so the placement is unique. The map puts 94 calibrations in Logic, 47 in Stellar, 10 in Behaviours, 2 in Unification and 1 in ProofTheory.
- **Subject.** What a calibration calibrates is kept apart from where it sits. The map's `subject` column names the main-library modules its docstring names, or else `claim: ` and the source claim it tests.
- **Calibrations above their subject.** Eleven calibrations sit above their subject, because they use ES2022's proof-structure tests as fixtures: nine calibrate Behaviours modules and two Stellar modules. Their subjects name those modules.

## 5. The certified family

The certified binary unifier and its bridge are unification by content.
- **The generic part** goes to `Unification/Certified/`: the bridge's five `BinaryUnifier*` modules, with FiniteModel's 18 modules in `Unification/Certified/FiniteModel/`. `FiniteModel` is a temporary name, kept during the migration to avoid churn. It describes the history of the implementation, not its role, and is not part of the architecture.
- **The stellar corollaries** go to Stellar. They discharge the unification hypotheses of stellar theorems. `BinaryUnifierCorrespondence` imports `ContractionStep`, `ContractionSequence` and `Execution` for them, three of the 29 exceptions. By PAR's measurement, once the nine Unification exceptions are gone, the family depends on Unification and Mathematics only, instead of 73 modules, 41 of them stellar.
- **Scoped equations.** `ScopedTerm σ ι`, `ScopedEquation σ V` and the hypothesis `hMGU` are parametric in the scope type: they are unification after renaming apart, so they stay in Unification. What is stellar is their instantiation at diagram occurrences, `DiagramOver.underlyingEquation` and `DiagramOver.equationsSolvable`, which move to Stellar. The user approved this placement on one condition: genuinely diagram-specific constructions, such as these two, remain in Stellar ([#58, record 7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140)).
- **The quarantine** stays during the migration. FiniteModel imports only FiniteModel, only the bridge imports both it and the rest of the main library, and CI builds the bridge separately. Step M2 rewrites the checker's paths for it. Whether the quarantine is still needed is reconsidered separately.

## 6. The models

`CaseTyped` and `LocalisedStellar` stay in `Experiments` for now, deferred in the map. Both sit above Logic: LocalisedStellar imports Logic, and CaseTyped imports LocalisedStellar.

When a model theory is established, it moves whole into `TranscendentalSyntax/Models/<Model>/`. Its definitions and results move together, not declaration by declaration, so that no definition is duplicated across libraries.

## 7. References

- **Exact resolution, as now.** A module token in the blueprint's §2 names a module exactly: [`check_blueprint_ledger.py`](../.github/scripts/check_blueprint_ledger.py) reads it as a module name, or as one after a library prefix (`TranscendentalSyntax.`, `Calibration.`, `Experiments.`). There is no suffix matching. A token that names modules in two libraries fails the check, so an ambiguous reference is never resolved by preferring one library to another. No token names two modules at S0.
- **Moves rewrite references.** Each move PR rewrites, by script, the §2 tokens and the docstring mentions of the modules it moves: `Syntax` becomes `Unification.Syntax`. This costs about 270 lines of §2 across the steps, and keeps ambiguity impossible.
- **Dated records** keep the names they were written with, as for renames: the blueprint's §5 batch records, and dated notes elsewhere.

## 8. The migration invariant

A move must preserve the mathematics, not only compile.

- **Inventories.** Before and after each move, the PR's author runs [`DeclarationInventory.lean`](../.github/scripts/DeclarationInventory.lean) and compares the two outputs with [`compare_declaration_inventories.py`](../.github/scripts/compare_declaration_inventories.py).
  - The inventory lists every project constant with its modules, its kind, a hash of its type, binder names included, a hash of its value, and its axioms.
  - Private and auxiliary names embed their module. The inventory normalises them before hashing, and the comparison matches them modulo their module.
  - A move passes only if the comparison reports nothing but module changes. The PR records the result.
  - The inventory takes about a minute, and CI does not run it.
- **What a move PR contains.**
  - The moved files, with their names unchanged, and their import lines.
  - The module names in the map, the roles file and the exceptions file.
  - The references of §7.
  - The CI constants that name the moved paths.

  Nothing else: no renames, no statement changes, no proof simplifications and no unrelated changes.
- **Renames** go in separate PRs, whose comparison lists exactly what they change in an allow-file.

## 9. The steps

1. **S0.** This contract, the map, the checks and the inventory. It moves nothing.
2. **M1 Mathematics** (15 modules), the pilot.
3. **M2 Unification** (36), with `Certified/`, the quarantine's new paths and 2 calibrations.
4. **M3 Stellar** (93), with 47 calibrations.
5. **M4 Behaviours** (13), with 10 calibrations.
6. **M5 ProofTheory** (31), with 1 calibration.
7. **M6 Logic** (89), with 94 calibrations.

Each step moves the calibrations placed in its unit.

The declaration moves that remove the 29 exceptions come next. Each is its own PR, which deletes the lines of the exceptions it removes. They follow the moves of both units involved, so that new modules land in their final directories.

P0, the `Papers` library, can come at any time; later moves edit its imports. The models are deferred (§6), and the twelve top-level experiments stay where they are.

## 10. Two tracks

The paper and the migration proceed in parallel, and neither waits for the other. The paper's track runs from source fidelity and novelty, through the compositionality mechanism and a positive theorem or an obstruction, to the manuscript and its formal correspondence. It needs no step of the migration: moves keep every public declaration's full name.
