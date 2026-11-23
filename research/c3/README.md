# #58 (C3) research probes

This branch, `research/c3-v0-probes`, archives the research probes of #58's C3 programme. It is
**never merged into `main`**. The probes are experiments: their results are recorded on #58, and
the general facts that survived review were promoted to the library by separate PRs (#359, #360,
#361 and others). Nothing here is part of the library's claims.

- **Base:** `main` at `08def59` (#361). Every probe compiles against it, except
  `V0WireIdentity` and the two that import it, `V0Cut` directly and `V0CutProofNets` through
  `V0Cut`: they need the library module `WireFusion` (branch `proofs/wire-fusion`, merged here).
- **Build and audit:** from the repository root, `bash research/c3/check.sh`. It builds the
  `Probe` library (`lakefile.toml`, auto-bound implicits on, as the probes were written with
  plain `lean`) and runs the repository's axiom audit, `.github/scripts/CheckAxioms.lean`, over
  every probe module. Every declaration is within `propext`, `Classical.choice`, `Quot.sound`;
  there is no `sorry` and no `native_decide`.
- **Notes:** `research/c3/notes/`, the study and experiment notes as written; most are posted
  on #58. They mention a working directory `$S` that no longer applies.
- **Tools:** `research/c3/tools/`: `TypeHashes.lean` (statement hashes,
  `lake env lean --run research/c3/tools/TypeHashes.lean > hashes.tsv`), `cmp_hash.py` (compare
  two hash files), `ci_local.sh` (the Lean workflow's checks, run locally in a worktree) and
  `components_partitions.py` (the partition-level check of `c3-v0-components.md`, in Python) and
  `sequent_partitions.py` (the sequent-level partition check of `c3-v0-soundness-scope.md`).

## The probes

`V0Experiment` contains a verbatim copy of `B2Experiment` (same namespace), so the two cannot be
imported together; `check.sh` audits them separately.

| Probe | Question | Note | #58 |
| --- | --- | --- | --- |
| `RelativeOneClass`, `PartialModel`, `PartitionModel` | MLL laws for the one-class observation | `c3-mll-laws-study.md` | 7045974534 |
| `ProofLikeCompletenessProbe` | Thms 6.11 and 6.14 for proof-like constellations | `c3-proof-like-completeness-study.md` | 7045643463 |
| `L52Conditions` | conditions for Lemma 5.2's identity | `c3-lemma52-conditions-study.md` | 7046061693 |
| `CutAdequacyProbe`, `LocatedViciousProbe` | cut elimination against execution | `c3-cut-adequacy-study.md` | 7046125554 |
| `PolarisedStrict`, `AtomBlind` | one-class completeness | `c3-one-class-completeness-study.md` | 7067765109 |
| `AtomIndex` | atom-index adequacy | `c3-atom-index-study.md` | 7075458421 |
| `B2Experiment` | the (b2) basis | `c3-b2-experiment.md` | 7075959200 |
| `V0Experiment` | (V0): transport, acceptance, rejection | `c3-v0-experiment.md` | 7076588946 |
| `V0AxiomRealised` | gate 1 in the permissive universe (the ghost) | `c3-v0-axiom-gate.md` | 7076981697 |
| `V0Compound` | gates 2 and 3 | `c3-v0-compound.md` | 7076981988 |
| `V0Objective` | the objective-instance universe `OU` | `c3-v0-objective.md` | 7077298554 |
| `V0Tree` | tree gluing; compound soundness for one sequent | `c3-v0-tree.md` | 7077882470 |
| `V0Nested` | the nested identity sequent | `c3-v0-nested.md` | 7080349040 |
| `V0Prefix` | unselected extra prefix colours | `c3-v0-prefix.md` | 7080543465 |
| `V0Generic`, `V0GenericAxioms` | the generic ⊗/⅋ interaction interface | `c3-v0-generic.md` | 7081034371 |
| `V0SelC` | a selected extra colour | `c3-v0-selected-colour.md` | 7081429195 |
| `V0Transport`, `V0TransportAxioms` | relational transport (fails at ⊗) | `c3-v0-transport.md` | 7081455370 |
| `V0Ident`, `V0IdentAxioms` | the identity route: relocation, coverage | `c3-v0-identity.md` | 7081998768 |
| `V0Coverage`, `V0CoverageAxioms` | signed coverage of identity vehicles: the ⊗ and ⅋ rules | `c3-v0-coverage.md` | 7082921854 |
| `V0Contraction`, `V0ContractionAxioms` | no new links; wire contraction; identity soundness given joint solvability | `c3-v0-contraction.md` | 7083796264 |
| none (tool `components_partitions.py`) | components of `M ⊎ T` for test–member pairs: none without a class, none cyclic | `c3-v0-components.md` | 7084650488 |
| `V0WireIdentity`, `V0WireIdentityAxioms` | identity soundness for every formula without joint solvability, the wires fused by the library's `WireFusion` | `c3-v0-wire-identity.md` | 7085378117 |
| `MLLPartitions`, `V0Partitions`, `V0PartitionsAxioms` | the partition theorem in Lean, without `OU`; test–member unions are spanning trees; `JointlySolved` and identity soundness for every formula | `c3-v0-partitions.md` | 7085744090 |
| `V0SoundnessScope`, `V0SoundnessScopeAxioms`; tool `sequent_partitions.py` | scoping cut-free soundness: the statement and its instances (`dc`, `dN`); freedom of test stars (`free_test_ground`); the ⊗ law | `c3-v0-soundness-scope.md` | 7086538373 |
| `MLLSequentPartitions`, `OrientedSolving`, `V0SequentSoundness`, `V0SequentSoundnessAxioms` | cut-free MLL soundness in `OU` for MIX-free derivations (`sequent_osequent`): the partition theorem for derivations (G1, without `OU`), oriented solving (G4, any constellation), the sequent frame and the class count; the earlier instances, identity soundness and proof nets as corollaries | `c3-v0-sequent-soundness.md` | 7087190208 |
| `V0ColourSelection`, `V0ColourSelectionAxioms` | (V0) under all colours against ES2022's disjoint behaviours: the two selections agree on `OU`; Def 3.15 in a strict and a weak reading; Def 5.14 holds at apart sites, and fails at the axiom over all constellations and in the joint universe, where the axiom is not sound; the printed Def 6.1 adapter; address-disciplined colours | `c3-v0-colour-selection.md` | 7095535266 |
| `V0Cut`, `V0CutAxioms`, `V0CutProofNets`, `V0CutProofNetsAxioms` | cut for (V0): the polarised cut of two MIX-free derivations executes to a MIX-free derivation's vehicle and lies in `osequent` (C1, `cut_execution`, `cut_osequent`); (c)'s semantic route does not apply (no located basis, no flip-closure, and none needed: the polarised cut wiring is (V0)'s identity); the rule for arbitrary members fails (`naive_cut_fails`); the axiom–cut step as two wire fusions, each `WireFusion` hypothesis discharged, the second in the first one's result, from at most one partner and one payload identification (C3); R1, added after posting: the same for two proof nets, typed `CorrectMLL` linkings at their oriented polarised vehicles (`cut_execution_nets`, `cut_osequent_nets`) | `c3-v0-cut.md` | 7096695393 |
| `V0Associativity`, `V0AssociativityAxioms` | associativity of (V0)'s connectives: closure at a formula's sites does not extend to a larger location (`tensor_closure_not_local`: `∅` lies in `⟦Xᵢ ⊗ Xⱼ^⊥⟧` and not in its pre-tensor's closure one site further, by a black hole at the foreign site); the library's `hBC` fails for every `⊢ C₁, Xᵢ^⊥, Xⱼ` (`hBC_fails`), and so does the `𝒰ᵒ` form of `SitesEliminable` (`not_eliminable`); the tensor and the local par are not associative on behaviours at pairwise apart sites (`tensor_not_assoc`, `par_not_assoc`); both bracketings of three conclusions lie in `osequent`, which is the local par for two (`osequent_two`); on the formula behaviours open, true by hand when the inner pair are atoms | `c3-v0-associativity.md` | 7098578076 |
| `V0Completeness`, `V0CompletenessAxioms` | typed proof-like completeness for (V0): the adapted switching tests (flipped at the negative leaves, one variable per ray) are tests, as witnesses of the dual formula's interface (`vtest_mem`, `vseq_mem`), and one variable per star is not (`shared_not_test`); polarity is not recovered in general (`osequent_Cnn`: `⊢ X₀^⊥ ⊗ X₀^⊥` has a member linking vehicle, untyped and not `CorrectMLL`); for a linking whose pairs join a positive leaf, first, to a negative one, membership gives `JoinsDual` (`joinsDual_of_osequent`) and `CorrectMLL` (`correctMLL_of_osequent`, through #356's `StrictOneP`), and with sequentialisation a MIX-free derivation whose vehicle presents the member (`completeness`); for mixed pairs the orientation is recovered (`polarised_of_mixed`), and on balanced sequents the polarity (`no_neg_at_pos`, `polarised_of_balanced`, `completeness_balanced`) | `c3-v0-completeness.md` | not posted |

The scope of every result is stated in its note: (V0) is an experimental reconstruction in the
objective-instance universe, with each formula's orthogonal at its own sites, not ES2022's universe
of all constellations. On that universe the site-only and all-colour selections agree
(`c3-v0-colour-selection.md`). The established reconstruction on `main` reads atom typing
syntactically (`JoinsDual`). The model itself is specified in
`notes/v0-specification.md` (#58 issuecomment-7096105061).
