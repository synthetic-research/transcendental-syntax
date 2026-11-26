# The multiplicative phase: foundational report

*26 November 2026. Part of #58 (C3). The report that the phase's sixth exit condition asks for.*

**Status.** Every result labelled [Lean main] is in the main or experimental library on `main` at e6fc81a, after package 8's last PR (#441). Appendix A gives the provenance of every result, and Appendix B says how each kind of evidence was checked.

**Contents.**
1. Setting, scope and the meaning of "static"
2. The four results
3. The results they rest on
4. The emergence results
5. Necessary assumptions
6. Negative results
7. Presupposed structure
8. The classification, with a fourth category
9. One identity, and the structural rules by source
10. Precedents and novelty
11. The Girard check
12. The next phase, as decided
13. Limitations and open checks

Appendix A. Provenance. Appendix B. Evidence labels, and how each kind was checked.

---

## Abstract

The phase asked a question about a stellar model of multiplicative linear logic without units (MLL). Which features of proofs emerge from interaction? Which are selected by observation? Which are presupposed by the mathematical language and construction? This report states what was proved, under which assumptions, and how each result is classified. It adds a fourth category to the three: structure **established by correspondence**. Such structure is specified independently of the interaction, realised by the interaction's own operation, and justified by theorems that relate the two. Composition belongs there.

**Four results meet the phase's research conditions.**
1. **Static correctness.** The cut-free derivations of the calculus G of generalised axioms correspond to the correct G-nets: up to G's moves on one side and up to presentation on the other. There is no hypothesis, and nothing executes.
2. **Static composition.** Block fusion is specified on blocks, addresses and variable classes, with no unification, and satisfies its laws with no hypothesis. The fusion of two correct G-nets is a correct G-net. G-nets up to presentation, with fusion, form a `∗`-polycategory with units. So do cut-free derivations up to the moves, with composition by cut elimination.
3. **Syntactic cut elimination for G.** Every derivation reduces to a cut-free one, every reduction preserves the static net, and any two cut-free reducts are related by the moves.
4. **The three-way correspondence.** Cut elimination (S), block fusion (C) and stellar execution (E) agree. S = C holds statically. C = E and S = E hold under `hMGU`, the existence of principal unifiers. `hMGU` stays an explicit premise: the bridge module proves it, outside the libraries' import boundary (§1.4). So the result is a conditional compositional correspondence in the localised stellar model.

All four results are on `main`, in the localised stellar model of the experimental library (role X). The model builds on generic results of the main library [Lean main]. The constructions S, C and E are defined independently of one another, and constant closures show it [computed].

**What emerges.** At degree 0, binary dual cells, from a one-class pole, a sign test with two constants, and zero defect; each hypothesis is necessary. At positive degree, generalised axioms, whose sector has a syntax, the calculus G. The sign-tested sector is closed under the interaction's own cut, and degrees add. One identity, `w(P) + w(Q) = 2(c − β₁)`, organises every result on the shape of cells [hand].

**Also in the report.**
- A combinatorial check of Girard's claim that closure under instantiation forces binary dual links. It is a theorem under a stated position-by-position reading [hand; computed, exhaustive up to 6 leaves]. That the reading is Girard's for links of arity other than 2 stays a hypothesis.
- The next phase, decided in outline. It asks which logical structures are determined by the conditions imposed on interaction and observation.

---

## 1. Setting, scope and the meaning of "static"

### 1.1 The logic and the scope

- **The logic.** MLL without units. Formulas are built from indexed atoms `Xᵢ` and `Xᵢ^⊥` with `⊗` and `⅋`: the type `MLL.Formula` has exactly these four constructors [Lean main]. Sequents are lists of formulas.
- **The phase was defined by six exit conditions.** Four are research conditions:
  1. static correctness;
  2. static composition;
  3. syntactic cut elimination;
  4. the three-way correspondence.

  The fifth is the promotion of the established results to the libraries. The sixth is this report. §2 states the results for conditions 1–4. Appendix A records condition 5, and §12.7 says when the phase closes.

### 1.2 Two kinds of result

- **Generic results** live in the main library (`TranscendentalSyntax`). They are model-free, and they assume only their own hypotheses. Typical ones are apart placements of the conclusion's length, nonempty sequents, and cut-free, MIX-free derivations. Examples are Theorem W, the sequentialisation of cell nets, proof identity, conflict preservation and the tree count.
- **Model results** live in the localised stellar model, an experimental model of the `Experiments` library (`Experiments/LocalisedStellar`). They rest on the contract H1–H4 of `LocalisedStellar.Core` (§1.3). Wherever something executes, they also take `hMGU` (§1.4).

### 1.3 The model's contract, and what the model is not

The contract is stated in full in `LocalisedStellar.Core` [reading of the module].
- **H1, relative orthogonality.** Orthogonality is relative to the location of the formula negated.
- **H2, a relocation basis.** An atom lives in the basis `Ωᵢ(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}`, and its other occurrences are relocations of it.
- **H3, the linear base and one-class counting.** A ray has at most one partner, supports are bounded, and there are finitely many classes. Orthogonality counts exactly one correct saturated class.
- **H4, site rays.** A ray is `±ℓ(t)`, with `ℓ` a stable site and `t` a plain payload. Two site rays link exactly when their signs are opposite, their sites agree and their payloads unify.

**What the model is not.**
- Its header says: "Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed."
- Its execution is the ray-injective reconstruction of ES2022's Def 2.27: each ray port of a diagram carries at most one link end (ES2020's Def 18, Eng's thesis §49.16). ES2022's Def 2.16 asks only for simple ray links, so the results do not cover every diagram that ES2022 admits [reading of the repository README and of `LocalisedStellar.Core`].

### 1.4 The two standing hypotheses

- **`hMGU`** is `∀ n, SingleEquationMGUExists MLL.signature (Fin n)`: every solvable single scoped equation over the model's signature has a principal unifier.
  - The bridge module `BinaryUnifierCorrespondence` proves `SourceStellar.ScopedEquation.singleMGUExists_fin_certified` for every signature, and an instance at `MLL.signature` elaborates with the standard axioms [Lean main].
  - The main and experimental libraries may not import the bridge. Inside them, every theorem in which something executes keeps `hMGU` as an explicit premise, its first explicit argument. This report does not call the premise discharged: the theorems that use it are conditional.
- **`hW`** is `CellNets.WitnessOrthogonal`, Theorem W as a proposition.
  - It is proved as `CellNets.witnessOrthogonal` [Lean main].
  - On `main`, every headline takes no `hW`. Forms named `_of` keep it as an explicit parameter, beside unconditional companions.

### 1.5 What "static" means

- **Static means independent of execution.** A static definition or theorem executes no cut, uses no interpretation and takes no `hMGU`.
- **Static does not mean constructive.** `Classical.choice` is used throughout: representatives, cut-free reducts and fusions are chosen. No algorithmic sequentialiser or normaliser is claimed.
- **Independence is a property of definitions.** Supporting proofs may reach other layers, provided no correctness argument is circular. Where a supporting proof crosses a layer, this report says so (§2.6).

### 1.6 Three constructions: S, C and E

| Name | Construction | Composition | Objects |
|---|---|---|---|
| **S**, proof theory | cut elimination on G-derivations | `derivCompE` | `DerivE`: cut-free derivations up to `GDeriv.Equiv` |
| **C**, combinatorics | fusion of blocks along cut wires | `netCompP` | `NetP`: G-nets at the roots up to presentation |
| **E**, interaction | stellar execution | `GNet.comp`, `netCompE` | `NetE`: G-nets up to `~E` |

"S = C", "C = E" and "S = E" name theorems saying that two of these agree.

### 1.7 Terminology

- **G and its derivations.**
  - A **generalised axiom** (`GAxiom`) is a list of entries (sign, atom index, variable). The entries of one variable share one atom index, at most one of them is positive, and some variable has a positive and a negative entry.
  - **G** (`GDeriv`) has the generalised axioms, `⅋`, `⊗`, adjacent exchange and cut. A derivation is **cut-free** when it has no cut.
  - **`GDeriv.Equiv`** relates two cut-free derivations of one sequent. It is generated by the **generic moves** (the exchange moves and the multiplicative commutations of cell derivations) and **G's two decoration moves**: (M2) renames an axiom's variables, and (M3c) reads an exchange directly below an axiom as the axiom with its entries exchanged.
- **Nets.**
  - The **net** of a cut-free derivation (`GDeriv.net`) has one block per axiom occurrence, each entry at the address of its leaf. Its constellation has one star per block.
  - A **G-net** (`GNet`) is a constellation with no plain ray, one star per block, the variable conditions, a polar pair in every star, and the **tree condition** (`TreeCondition`). The tree condition says that the star partition is a tree with every member of the dual witness family (`DualWitFamily`), for every bound on the keys of the leaves. A member of that family is a union of one witness partition of the dual of each placed formula.
  - A constellation is **G-shaped** (`GShape`) when it satisfies the G-net conditions other than the tree condition.
- **Equivalences of constellations.**
  - **Presentation equivalence** (`PresentationEquivalent`) is equality up to renaming variables and reordering.
  - **`~ps`** (`PlainSiteEquivalent`) is presentation equivalence once the sites of plain rays are forgotten.
  - **`~E`** (`ErasedEquivalent`) is agreement once plain rays are erased. It is coarser than `~ps`.
- **The model's observation.**
  - The **members** of a placement are the constellations of its interpretation (`placed`).
  - The **sign test** (`signTest`) is one test with two constants. A member that passes it is **sign-tested**.
  - An **admissible arrow** (`IsAdmissibleArrow`) is admissible at each of its entries, a condition of coverage and sign. The canonical identity is a unit exactly on admissible arrows (E8 in §8.2).
  - A **definable arrow** (`IsDefinableArrow`) is an admissible arrow that is wire-shaped. Up to the sites of plain rays, the definable constellations are exactly the interpretations of MLL derivations (`definable_iff_wireShaped`, with `hMGU`).
- **Degree and charge.**
  - The **defect**, or degree, of a sequent with `n` leaves and `k⊗` tensors is `δ = n − 2(k⊗ + 1)`.
  - The **charge** of a sequent `Γ` at an atom index `i` is `qᵢ(Γ) = #Γ(Xᵢ) − #Γ(Xᵢ^⊥)`, its leaves `Xᵢ` minus its leaves `Xᵢ^⊥` (`charge`, [Lean research, unelaborated]). The charge `q` is the vector of the `qᵢ`. In §11, following Girard, a "variable" is a propositional variable, that is, an atom. In G, a variable is the variable of an entry, which is a different thing.
- **"Fusion"** has two senses.
  - **Axiom fusion** merges two axioms into one generalised axiom (`gAxiom_fuse`). It gives MIX by fusion.
  - **Block fusion** merges blocks along cut wires (`IsFusion`). It gives static composition.
- **A1 and A2.**
  - **A1**, the representation theorem: sign-tested arrows correspond to G-nets.
  - **A2**, the correspondence between derivations up to the moves and G-nets: its kernel and its surjectivity.
- **Abbreviations.**
  - **ES2022**: Eng and Seiller, *Multiplicative linear logic from a resolution-based tile system* (arXiv 2207.08465v1), the model's main source.
  - **ES2020**: Eng and Seiller, *Stellar resolution: multiplicatives* (arXiv 2007.16077v1).
  - **Eng**: Eng's thesis, *An exegesis of transcendental syntax* (HAL tel-04179276v2).
  - **TS I**, **TS IV**: Girard's *Transcendental Syntax I* and *IV*.
  - **RST**: Ragot, Seiller and Tortora de Falco, *Linear realisability over nets: multiplicatives* (arXiv 2411.17486).
  - **IG**: Seiller's interaction graphs.
  - **CCRW**: Castellan, Clairambault, Rideau and Winskel, *Games and strategies as event structures*.

### 1.8 Evidence labels

Every claim carries one of these labels. Appendix B says how each kind was checked.
- **[Lean main]**: a declaration of the main or experimental library on `main`, elaborated with `#check` and `#print axioms`. Every such declaration uses at most `propext`, `Classical.choice` and `Quot.sound`.
- **[Lean research]**: a declaration on the research branch, elaborated there with the same axioms. "Unelaborated" means it was read but not elaborated.
- **[hand]**: an argument written out and checked by a reader.
- **[derived]**: a reader's proof about another paper's setting (RST, IG).
- **[computed]**: the output of a script or of a constant-closure measurement.
- **[reading]**: from a source, with its page.
- **[hypothesis]** and **[analogy]**: what the words say.

Exhibited mechanism, hypothesis and analogy are kept apart. A causal sentence without [Lean …], [hand] or [derived] is a hypothesis.

---

## 2. The four results

The results are given in dependency order. Cut elimination (condition 3) comes before static composition (condition 2), because composition on derivations is defined by weak normalisation.

### 2.1 Static correctness (exit condition 1) [Lean main]

**The static correspondence** (`GDeriv.net_correspondence_static`, module `GStaticCorrectness`). For every sequent `Γ`, with no hypothesis:
- **(i) the kernel.** For cut-free `d` and `d'`, the nets are presentation-equivalent exactly when `GDeriv.Equiv d d'`. This is `GDeriv.net_presentationEquivalent_iff`.
- **(ii) surjectivity.** Every G-net at the roots of `Γ` is presented by the net of a cut-free derivation. This is `GNet.exists_gderiv_net` for `Γ ≠ []`; at `Γ = []` there is no G-net (`GNet.nil_elim`).
- **(iii) membership.** The net of every cut-free derivation is literally the stars of a G-net, `GDeriv.gnetStatic`, whose stars are the net (`GDeriv.gnetStatic_stars`).

So `[d] ↦ [d.net]` is a bijection from cut-free derivations up to `GDeriv.Equiv` onto G-nets up to presentation. As a map of quotients it is `derivToNetS`, and §2.3 shows that it carries composition to composition.

**Where Theorem W enters.**
- The net of every cut-free derivation is G-shaped, with no hypothesis (`GDeriv.net_gShape`).
- It satisfies the tree condition by Theorem W (`netsTreeCondition`). The form with Theorem W as a parameter is `netsTreeCondition_of`.

**The criterion.** Take a G-shaped `Ψ` at the root placement of `Γ`.
- The tree condition holds exactly when it holds against the switchings (`switchingTreeCondition_iff_treeCondition`), and one key bound suffices (`treeCondition_of_switchingTreeCondition`).
- For `Γ ≠ []`, it holds exactly when the cell net of `Ψ` is Danos–Regnier correct and connected (`treeCondition_iff_correct`).
- For `Γ ≠ []`, it holds exactly when `Ψ` presents the net of a cut-free derivation (`treeCondition_iff_derivable`).

**The stellar readings** are the only forms that take `hMGU` [Lean main]:
- `GDeriv.gnet_eq_gnetStatic`: the executing G-net of a derivation equals the static one;
- `GDeriv.gnet_erasedEquivalent_iff` and `GNet.exists_gderiv`: the kernel and surjectivity up to `~E`.

**Qualifications.**
- **What is proved:** well-definedness, injectivity, surjectivity and membership. The bijection of quotients with its operations is `derivIsoS` (§2.3).
- **The criterion's converse uses sequentialisation** (`CellNets.sequentialises`).
- **The decoration moves are needed relative to the given generators, not globally minimal.** The witnesses are `ReindexExample.not_generic`, `ReindexExample.not_rename`, `RenameExample.not_generic` and `RenameExample.not_reindex` [Lean main].
- **The kernel reaches the definition of correctness in a supporting proof.** Its proof goes through Theorem K: `CellNets.proofIdentity`, then `CellNets.commutationLayer`, then `CellNets.ODeriv.equiv_of_cells_perm`, which uses `CellNets.ODeriv.Of.net`. So it reaches `CellNets.Correct` and desequentialisation (`CellNets.desequentialises`), but not sequentialisation or execution [computed]. It is not circular.

### 2.2 Syntactic cut elimination (exit condition 3) [Lean main]

**The calculus with cuts.**
- G has a positional cut, `GDeriv.cutAt`.
- It has thirteen rules (`GDeriv.CutRed`): ten commutations, the two key cases (`tensorPar`, `parTensor`) and the axiom case (`axAx`).
- They apply in any context (`GDeriv.Step`), closed reflexively and transitively (`GDeriv.Steps`).
- Modules: `GExchangeWords`, `GCutReductions`, `GCutElimination`.

**The atomic case is one operation** (`cutMerge`, `gAxiom_cutMerge`). Cut an entry of one generalised axiom against an entry of another, with opposite signs and the same atom index. The merge is a generalised axiom, concluding both conclusions without the cut formulas. The cut condition gives the two hypotheses (`gAxiom_cutMerge_of_dual`).

**Weak normalisation** (`GDeriv.exists_cutFree_steps`). Every G-derivation, with cuts anywhere, reduces in finitely many steps to a cut-free one, with no hypothesis. The strategy takes the topmost cut first (`GDeriv.cutAt_normalises`).

**The static net with cuts, preserved by every rule.**
- `GDeriv.staticBlocks` (and `GDeriv.staticNet`) is defined by structural recursion, with a block fusion at each cut, and with no reduction and no correctness.
- It is the net, literally, on cut-free derivations (`GDeriv.staticBlocks_eq_blocks`), and the fusion of the operands at a cut-form (`GDeriv.staticBlocks_cutForm`).
- Every reduction preserves it up to presentation of blocks (`GDeriv.Steps.staticBlocks`), with no hypothesis.

**S = C at the cut-form, and uniqueness modulo the moves.**
- The net of every cut-free reduct of a cut-form presents the block fusion of the operands' nets (`steps_cutForm_net`).
- Two cut-free reducts of one derivation are `GDeriv.Equiv` (`GDeriv.normalForm_equiv`). The proof goes through the static net and A2's static kernel, with no confluence.

**Scope.** Cut elimination here is weak normalisation plus uniqueness modulo the moves. Strong normalisation, confluence and canonical normal forms are neither needed nor claimed.

**Independence** [computed].
- The closure of `GDeriv.exists_cutFree_steps` has 2,311 constants. It contains no net, block, correctness, interpretation, fusion, execution or `hMGU` constant.
- `GDeriv.normalForm_equiv` reaches the static net and block fusion. Through the kernel and Theorem K, as in §2.1, it also reaches `CellNets.Correct` and desequentialisation, but no sequentialisation constant. These are dependencies of a supporting proof, which §1.5 allows.

### 2.3 Static composition (exit condition 2) [Lean main]

**Block fusion as a specification** (`IsFusion`, module `StaticFusion`).
- It is defined on blocks, addresses and variable classes, with no derivation, no cut elimination, no execution and no unification.
- `IsFusion W bs out` holds when `out` has one block per component of the blocks and wires. Each block holds its component's entries off the wire ends, and two variables of one component get one name exactly when the wires link them.
- `fuseBlocks` chooses a fusion. `fuseCut` places the two operands as the executed composite places them.

**Its laws hold with no hypothesis** (`fusionLaws : FusionLaws`, module `StaticFusionLaws`).
- F0 and F0′ say that equivalence of blocks is exactly presentation equivalence of block nets.
- There are uniqueness (`IsFusion.unique`) and existence (`IsFusion.exists_fusion`).
- F1–F7: input permutation and variants, decomposition, naturality, inert blocks, **F5 the atomic case** (`isFusion_blockMerge`), **F6 units**, which hold up to presentation only, and bound ends.
- No law needs correctness.

**Closure** (module `GNetStaticComposition`). The fusion of two G-nets is a G-net: `GNet.fuseBlocks_gnet`, `fuseClosed` and, for relocation, `actClosed`, all with no hypothesis. The forms with Theorem W as a parameter are `GNet.fuseBlocks_gnet_of`, `fuseClosed_of` and `actClosed_of`. The proof takes route **R-a**:
1. sequentialise the operands into cut-free derivations (`GNet.exists_gderiv_net'`);
2. reduce their cut-form to a cut-free derivation by weak normalisation;
3. apply S = C (`steps_cutForm_net`);
4. the net of the reduct is G-shaped and satisfies the tree condition by Theorem W;
5. move both properties along the presentation.

**The two compositions.**
- **`netCompP` on `NetP`** (G-nets at the roots, up to presentation) is the class of the block fusion.
  - It is defined from fusion alone, and closure enters as a proposition, `hC : FuseClosed`. Relocation is `netActP`, which takes `hA : ActClosed`.
  - The identity `netIdentP` is the class of the static G-net of the identity derivation. Its definition carries Theorem W's proof, through `GDeriv.gnetStatic`.
- **`derivCompE` on `DerivE`** (cut-free derivations up to `GDeriv.Equiv`) is the class of a cut-free reduct of the cut-form of representatives. The representatives and the reduct are chosen, by weak normalisation (module `GDerivationComposition`).
  - Because the representatives are chosen, the definition carries no proof that the choice does not matter. That fact is `derivCompE_mk`: the value is the class of every cut-free reduct of every pair of representatives.
  - Its proof goes through the static net, block fusion and A2's static kernel (`cutForm_reducts_equiv`). Uniqueness of the normal forms of one derivation does not suffice by itself.
  - The action `derivActE` is the exchange word of a permutation; its well-definedness by A2's kernel is part of its definition. The identity `derivIdentE` is the class of the identity derivation.

**The structure.** Both are `∗`-polycategories with units, in the sense of Shulman's Definition 7.2 as the module `StarPolycategoryLaws` transcribes it [reading of the module]:
- `netP_rightStarUnits hC hA` [Lean main];
- `derivArrows_rightStarUnits hC hA` [Lean main], whose laws are carried over from `NetP`.

The units come from F6 and the η-blocks of the identity derivation. Equivariance and associativity, sequential and parallel, come from F1–F4, chiefly decomposition (F2) and naturality (F3). Closure is a parameter, instantiated by `fuseClosed` and `actClosed`.

**A static isomorphism carries one composition to the other.**
- `derivToNetS` (`[d] ↦ [d.net]`) is well defined and injective by A2's kernel, and onto by sequentialisation.
- It carries `derivCompE` to `netCompP` (`derivToNetS_derivCompE`, which is S = C on classes), `derivActE` to `netActP`, and `derivIdentE` to `netIdentP`.
- So it is an isomorphism of the operations, `derivIsoS hC hA` [Lean main].

**Independence** [computed]; the full table is in §2.6.
- `derivCompE`'s definition uses no fusion, no net of a derivation, no execution, no Theorem W and no `CellNets.Correct`.
- `netCompP`'s definition uses no reduction, no sequentialisation, no Theorem W and no constant of G's derivations at all.
- **The precision that matters:** these figures are for the definitions, with closure as a parameter. An expression with closure instantiated, such as `netCompP fuseClosed`, carries `fuseClosed`'s proof. That proof uses weak normalisation, the cut reductions, S = C, sequentialisation and Theorem W. Keeping closure a parameter is what separates route R-a from the definitions.

### 2.4 The three-way correspondence (exit condition 4)

**S = C, statically** [Lean main] (`composition_static`, module `GDerivationComposition`). For cut-free operands:
- the cut-form has a cut-free reduct;
- any two cut-free reducts are `GDeriv.Equiv`;
- the net of each presents the block fusion `blockNet (fuseCut A … d₂.blocks d₁.blocks)`.

On classes, S = C is `derivToNetS_derivCompE`, and `derivIsoS` packages it with the action and the identities.

**C = E and S = E, a conditional compositional correspondence** [Lean main] (modules `CompositionExecution` and `CompositionAgreement`). Every execution-dependent statement in this block takes `hMGU` as its first explicit argument. The static identification `GNet.presentationEquivalent_iff_erasedEquivalent` and the identity lemma `netIdentP_eq_netIdentE` take none.
- **The core** (`CompositionExecution.fuseBlocks_presents_wiredCut`). Take G-nets `N₁` on `(A, w) :: Γ` and `N₂` on `(A^⊥, v) :: Δ`, all apart, whose stars are the nets of block lists `F` and `G`. The fusion of `F ++ G` along `cutWires A w v` presents the wired cut.
  - The frozen contraction of the union is decoded into blocks, and the decoded blocks are shown to be a fusion: `CompositionExecution.isFusion_decode` establishes the specification `IsFusion` for them.
  - Uniqueness and the bridge (F0) then compare it with the independently defined static fusion. No law of fusion is assumed for the decoding.
- **C = E at three levels,** instances of the core at the executed composite's placement, stated against the fusion and not against the atomic merge:
  - two generalised axioms: `fuseCut_ax_plainSite_repComp`;
  - cut-free derivations: `fuseCut_blocks_plainSite_repComp`;
  - G-nets at the roots: `fuseCut_plainSite_repComp`.

  For `GNet.comp` at any apart placement it is `CompositionExecution.fuseBlocks_presents_comp`.
- **Every reduction preserves the interpretation:** `GDeriv.Step.interp` and `GDeriv.Steps.interp`.
  - The proof goes through the static net: `GDeriv.interp_eq_staticNet` says that the interpretation of a derivation with cuts is the class of its static net.
  - That theorem rests on `GDeriv.exists_cutFree_interp`, which uses weak normalisation, with S = C and C = E at each cut.
  - No stellar law is proved rule by rule.
- **On the quotients:**
  - static composition, relocation and identities are the executed ones: `netCompP_eq_netCompE` (with `hC`), `netActP_eq_netActE` (with `hA`) and `netIdentP_eq_netIdentE`;
  - `netIsoPE hC hA` packages them as an isomorphism of `∗`-polycategories with units from `NetP` to `NetE`.
  - The identification is static. On G-nets, presentation equivalence is `~E` (`GNet.presentationEquivalent_iff_erasedEquivalent`, with no `hMGU`). It is not a global identification of `~ps` with `~E`.
- **S = E without reconstruction:**
  - `composition_execution` gives C = E for the operands' nets. It also says that the interpretation of every cut-free reduct of the cut-form is the composite of the interpretations;
  - `interpD_derivCompE` (up to `~ps`) and `interpE_derivCompE` (up to `~E`) say the same on classes: the interpretation of `derivCompE` is the composite of the interpretations;
  - `derivHomIsoS` composes `derivIsoS`, `netIsoPE` and `gnetIso` (`StarIsoUnits.trans`), and `derivHomIsoS_toFun` says that its map is the interpretation.

  Nothing here uses the reconstruction-based composition `compD`. No statement of these modules mentions it, and the closures of `composition_execution` and `interpD_derivCompE` contain nothing of it [computed].
- **What is claimed, and what is not.**
  - Three compositions are kept apart: the syntactic composition (`derivCompE`), static fusion (`netCompP`) and execution (`GNet.comp`, `netCompE`).
  - They are proved to agree under the explicit premise `hMGU`.
  - This is not a composition theorem for arbitrary regimes.

**Independence of S = C** [computed]. The closure of `composition_static` has 6,733 constants. None comes from execution, `hMGU`, the interpretation, the wired cut, frozen contraction or the sign test. It reaches the static net and fusion, and, through the kernel, `CellNets.Correct` and desequentialisation. It reaches no sequentialisation.

**Dependencies to keep in view** [computed].
- The interpretation of G inherits the main library's MLL+MIX sequentialisation. The closure of `GDeriv.interp` contains `Sequentialisable`, with its MIX case, and `exists_derivation_of_correctMIX`. So every agreement theorem stated through the interpretation inherits it.
  - The derivation forms of C = E reach it through `GDeriv.interp_eq_net`.
- The G-net form decodes cells through `GShape`.
- The core reaches neither. Its closure (8,792 constants) has no sequentialisation, no `GShape` and no interpretation of derivations.

### 2.5 Where the two standing hypotheses are used

| Hypothesis | Where it is used | Status |
|---|---|---|
| `hW` (Theorem W) | The tree condition for nets of derivations (`netsTreeCondition`), hence (iii) of §2.1 and the criterion. The closure of fusion and relocation (route R-a). The identity `netIdentP`. Not in `composition_static`, cut elimination or the laws of fusion. | Proved in the main library (`CellNets.witnessOrthogonal`), and discharged in every main headline. Only the `_of` forms keep it as a parameter [Lean main]. The agreement theorems on the quotients take the closure parameters `hC` and `hA` in its place. |
| `hMGU` | Only where something executes: `GDeriv.interp`, `GNet.comp`, the wired cut, and the composites of the agreement theorems | An explicit premise, the first explicit argument of the 52 declarations of `CompositionExecution` and `CompositionAgreement` that take it. It is proved in the bridge module, outside the libraries' import boundary, and instantiated there at `MLL.signature` [Lean main]. In the closures of the static layers, no constant has a type that mentions `SingleEquationMGUExists`, before or after these modules [computed]. |

### 2.6 Independence, measured

Each row is a constant closure on `main` [computed]. The method and its limits are in Appendix B.

| Root | Constants | Reaches | Does not reach |
|---|---|---|---|
| `derivCompE` (S's composition) | 2,470 | G's syntax, the cut reductions, weak normalisation, the generic moves | fusion, a net or block of a derivation, `CellNets.Correct`, sequentialisation, Theorem W, execution, `hMGU` |
| `netCompP` (C's composition, closure as a parameter) | 3,920 | blocks, fusion, G-nets | any constant of G's derivations, cut reduction, sequentialisation, Theorem W, correctness, execution, `hMGU` |
| `GNet.comp`, `netCompE` (E's composition) | 8,064 and 8,225 | the wired cut | block fusion (`IsFusion`, `fuseCut`, `fuseBlocks`), cut reduction, the static net, sequentialisation, Theorem W |
| `fusionLaws` | 3,346 | blocks and wires | G's derivations, cut reduction, sequentialisation, correctness, Theorem W, execution, `hMGU` |
| `GDeriv.exists_cutFree_steps` | 2,311 | G's syntax and rules | nets, blocks, correctness, interpretation, fusion, execution, `hMGU` |
| `GDeriv.normalForm_equiv` | 6,578 | the static net and block fusion, A2's kernel, Theorem K, `CellNets.Correct`, desequentialisation | sequentialisation, execution, `hMGU` |
| `composition_static` | 6,733 | the same as the row above | sequentialisation, execution, `hMGU`, the interpretation, the wired cut, frozen contraction, the sign test |
| `fuseClosed` (the closure proof) | 8,347 | weak normalisation, the cut reductions, S = C, sequentialisation, Theorem W | `hMGU`: no constant whose type mentions `SingleEquationMGUExists` |
| `netIdentP` | 3,864 | Theorem W's proof, through `GDeriv.gnetStatic` | cut reduction, sequentialisation, correctness |
| `derivActE` | 4,993 | A2's kernel: `CellNets.Correct`, desequentialisation | fusion, sequentialisation, Theorem W, execution, `hMGU` |
| `GDeriv.net_correspondence_static` | 7,006 | Theorem W's proof, sequentialisation | `hMGU`, the wired cut, the interpretation |
| `CompositionExecution.fuseBlocks_presents_wiredCut` (the core of C = E) | 8,792 | the wired cut, fusion and its laws | sequentialisation, `GShape`, the interpretation of derivations |

**What the table shows.**
- The three compositions are independent in their definitions.
- `derivIdentE` (1,751 constants) and `netActP` (3,898) reach none of the excluded layers either.
- `derivActE` holds the kernel's proof, and `netIdentP` holds Theorem W's.
- The well-definedness theorem of S's composition, `derivCompE_mk`, goes through C's static net. That is a supporting proof, not the definition.

---

## 3. The results they rest on

### 3.1 Generic results of the main library [Lean main]

| Result | Statement | Lean |
|---|---|---|
| **Theorem W** | Take any cell signature, a cut-free, MIX-free cell derivation `d` of `Γ`, and apart addresses `ws` of `Γ`'s length. Then the cell partition of `d.cellsAt ws` is a tree, below any key bound, with every member of `DualWitFamily`. | `CellNets.cellsAt_orth`, `CellNets.witnessOrthogonal` (`CellNetWitnesses`) |
| Its ⊗ step, gluing | Two trees on apart sides, glued at one block of each, give a tree. | `SitePartition.tree_fuse_union` (`PartitionGluing`) |
| **Lemma Sw** | Every switching partition of `C` is a witness partition of `C^⊥`. It uses no axioms at all. | `SitePartition.switchPart_wit` (`SwitchingPartitionWitnesses`) |
| **The locally coloured Yeo principle** | Lemma 3.4, Theorem 3.6 and Lemma 3.7 of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair (arXiv 2603.03262). | `LocalYeo.principle` (`LocalYeo`) |
| The partition-tree bridge | One direction only: a partition tree gives a tree of the kernel graph. The converse is not formalised. | `SitePartition.Tree.isTree_kernelGraph` (`PartitionTreeGraph`) |
| **Cell nets** | Desequentialisation, and sequentialisation of correct, connected cell nets on nonempty apart placements. | `CellNets.desequentialises`, `CellNets.sequentialisation` (`CellNetDesequentialisation`, `CellSequentialisation`) |
| **Proof identity** | At an apart placement of `Γ`'s length, two cell derivations of `Γ` have the same placed cells up to order iff they are related by the exchange moves and the multiplicative commutations. | `CellNets.CDeriv.cellsAt_perm_iff`, `CellNets.proofIdentity` (`CellProofIdentity`) |
| Its layers | Theorem X: equal erasures iff exchange-equivalent. Fact C: the Coxeter presentation of Sₙ. Theorem K: the commutations are complete. | `CellNets.CDeriv.erase_eq_iff_xequiv`, `Coxeter.presentation`, `CellNets.commutationLayer` |
| **The tree count** | For a tree of two partitions, `edgeCount + 1 = \|P\| + \|Q\|`. With no singleton block, `2\|P\| ≤ n`. | `SitePartition.tree_count`, `SitePartition.blockCount_two` (`PartitionTreeCount`) |
| **Conflict preservation** | The abstract closure principle for cells and links: with a counting forest condition, links of opposite signs and polar cells, two free occurrences have opposite signs and identified payloads. | `ConflictPreservation.polar_free_pair` (`ConflictPreservation`) |

**Notes.**
- **Theorem W against the classical result.** On total partitions of the leaves, Theorem W is the inclusion of the organisations of `F` in `W(F^⊥)^⊥` [reading of Acclavio–Maieli, CSL 2020, Def 37]. New in it are the derivation-indexed form, for cells of any arity at every apart placement, and its direct induction.
- **The scope of proof identity.** The moves are generic, and G's decoration moves are added in the model (§2.1). The theorem holds at one apart placement of the conclusion's length at a time.
- **The closure of proof identity.** The closure of its three headlines contains no Local Yeo theorem, no sequentialisation, nothing of G and nothing stellar. It uses desequentialisation [computed].
- **Its precedent.** For MLL it is the theorem that proof nets identify proofs modulo rule commutation. Van Glabbeek and Hughes prove it for MALL⁻ (arXiv 1609.04693, Theorem 1). The proof here follows theirs, with binary axioms replaced by axiom variants [reading]. Danos and Regnier's 1989 paper was not accessible.

### 3.2 The calculus G and G-nets in the model [Lean main]

- **The calculus G** (`GAxiom`, `GDeriv`, module `GeneralisedAxiomSyntax`).
  - G, the calculus M (MLL with MIX and atomic weakening, with cut) and M without MIX prove the same sequents, with and without cut: `gProv_iff`, `gProv_iff_mixFree`, `gProvCF_iff_mixFree`.
  - Axiom fusion stays in G: `gAxiom_fuse`.
  - *Qualifications.* G's decorated proof objects are not its provable sequents. `GDeriv.ofDerivation` is an inclusion of MIX-free MLL derivations, not a bijection. The provability equivalences are about provability, not proof identity or cut elimination.
- **G-nets and A1** (`gnet_represents`, module `GNets`).
  - For an apart placement, every G-net is sign-tested.
  - Every sign-tested arrow is `~E`-equivalent to a G-net.
  - On G-nets, `~E` is `~ps`.
  - No `hMGU` is needed. As an isomorphism of `∗`-polycategories with units from `NetE` to the sign-tested arrows up to `~E`, A1 is `gnetIso` (`hMGU`).
- **The executed composite.** `GNet.comp` is the G-net of the wired cut, which executes. `gnetComp_fusedBlocks` describes it relationally, through the fused blocks (`hMGU`).
- **The interpretation is the class of the net:** `GDeriv.interp_eq_net` and `GDeriv.gnet` (`hMGU`).
- **A2's surjectivity and kernel** are `GNet.exists_gderiv_net` and `GDeriv.net_presentationEquivalent_iff` (§2.1).

---

## 4. The emergence results

### 4.1 Theorem E, abstractly [Lean research]

**The statement** (`ProbeEmergence.theoremE_binary`). Take partitions `P` (the cells) and `Q` (a test) of the same sites, and assume:
- **(T)** they form a tree;
- **the count**: `|Q|` is the number of sites minus `k⊗`;
- **(S1)** no cell is a singleton;
- **(Z)** the sites number `2(k⊗ + 1)`.

Then `|P| = k⊗ + 1`, and every cell has exactly two sites. With **(S2)**, which asks that two-site cells carry dual labels, every cell is a dual pair (`ProbeEmergence.theoremE_pairs`).

**On the research branch the count and the binarity are separate statements** [Lean research]:
- `ProbeEmergence.count_of_tree`: from the tree and the count `|Q| = n − k⊗`, `|P| = k⊗ + 1`;
- `ProbeEmergence.binary_emergence`: from (S1) and `2|P| = n`, binarity.

**Each hypothesis is necessary** [hand]. The smallest witnesses are:
- without (T): one 4-cell at `⊢ X⊗X⊥, X, X⊥`, where `β₁ = 1`;
- without (S1): `{0}{1 2 3}` at the same sequent, which is a tree;
- without (S2): one binary cell at `⊢ X, X`;
- without (Z): one ternary cell at `⊢ X, X⊥, X`.

### 4.2 Degree 0 in the model [Lean main]

- **The count.** Every member has `stars + missing leaves = k⊗ + 1` (`member_count`). Its proof uses the one-class partition theorem (`placed_starPartition_orth`) and the tree count [computed].
- **The sign test is definability at degree 0.** Take an admissible arrow on a nonempty sequent with `2(k⊗ + 1) = n`. It passes the sign test exactly when it is `~E`-equivalent to a definable arrow (`signTest_iff_definable`, with `isSignTestedArrow_degree_zero_iff`).
- **Definability is a pairing of variables,** with no switching condition in the statement (`isDefinableArrow_iff_pairing`). Up to the sites of plain rays, the definable arrows are the interpretations of MLL derivations (`definable_iff_wireShaped`, `hMGU`).
- **Degree 0 up to `~E` is MLL's cut-free proof nets.**
  - Over a sequent of defect 0, sending a correct linking to the `~E`-class of its vehicle is a bijection onto the sign-tested arrows up to `~E`: `linkingToErased_bijective` (`hMGU`). A correct linking is a cut-free MLL proof net.
  - With the executed composite, the sector is isomorphic, as a `∗`-polycategory with units, to the definable arrows up to `~E`: `degreeZeroIso` (`hMGU`).
- **Proofs form a behaviour.** Up to `~E`, the definable arrows are their own biorthogonal (`definable_biorthogonal`).

### 4.3 The graded sector and G [Lean main unless marked]

- **For a member of a nonempty apart placement that passes a colour test, the defect is the excess of the stars, and it is non-negative:** `defect_eq_starSum` and `defect_nonneg`. Each leaf is held once, and each star holds at least two leaves. For general members only the count holds: stars plus missing leaves make `k⊗ + 1` (`member_count`).
- **The sign-tested members are characterised syntactically** (`signTested_iff_variableSide_variableClasses`). At an apart placement, a member is sign-tested exactly when, after its plain rays are erased, it has the variable side condition, the variable-class condition and polar conflicts. This is a full equivalence.
- **Closure under the interaction's cut, in every degree.**
  - Sign-tested members are closed under the wired cut, and degrees add: `signTested_wiredCut` (`hMGU`) and `defect_cut`.
  - The proof uses no count, no wire shape and no G. The cut wiring's own membership is proved through η-expansion [computed: the closure of `signTested_wiredCut` contains `Derivation.etaExpansion` and no G constant].
  - Acyclicity enters through the good-star lemma `ConflictPreservation.exists_good_star`, not through the abstract principle `polar_free_pair`. The bridge between the model's closure and that principle is [hand], not formalised.
- **Exactly the degrees `d ≥ 0` are inhabited** (`signTestedHom_degree_iff`, `hMGU`). At degree 1 the lone-leaf star is the witness (`oddStar_signTestedAt`).
- **MIX fails on members** (`genericPairAt_not_par`), **but returns through axiom fusion** (`fusedStar_mem`, `gAxiom_fuse`). Each fused pair costs 2 in degree.
- **The inhabited grades.** The pairs (defect, charge) that are inhabited are exactly those with `‖q‖₁ ≤ δ` and `δ ≡ ‖q‖₁ (mod 2)`. They form the monoid generated by `(1, ±eᵢ)`: `inhabited_iff` and `inD_iff_generated`, on the profiles research branch [Lean research, unelaborated].

### 4.4 Other settings

- **RST, an independent second instance.**
  - Theorem Z: in MLL✠ nets with basis **1**, the daimons are binary at zero defect [derived].
  - Each orientation balances `#⅋ = #⊗`. So odd degrees are empty, every even degree is inhabited, and the charge is 0 [derived; computed].
  - At `⊢ X, X⊥, Y, Y⊥` the 4-ary daimon `✠₄` belongs to every exact basis (Prop Z′). So (Z) cannot be dropped [derived].
- **IG, a non-instance that marks the limit.**
  - `σ* = (0 3 4 1 2 5)` at `⊢ X⊗X⊥, X⊗X⊥, X, X⊥` is one genus-1 6-cell that passes every switching test. Binarity does not emerge there [derived; computed].
  - The genus count is `c(στ) = 1 + b₁ − 2g` [derived].

---

## 5. Necessary assumptions

| Assumption | Where it enters | Evidence that it is needed | Label |
|---|---|---|---|
| `hMGU` | Everything that executes | No necessity question arises. It is proved in the bridge module, outside the libraries' import boundary, and stays an explicit premise inside them (§1.4). Its content, first-order unification with principal unifiers, is presupposed (P4). | [Lean main] |
| `hW` | The tree condition for nets of derivations, closure (route R-a), `netIdentP` | None needed: it is Theorem W. | [Lean main] |
| Apartness of the placement | Almost every theorem. Cell partitions, and unions of witness partitions, are partitions only on apart domains, so `WitnessOrthogonal` assumes it. | Counterexamples exist for internal lemmas only: `CellNets.ODeriv.Of.perm_of_apart` and `CellNets.ODeriv.StepIn.of_iff`, and A2's decoding (`presentationEquivalent_ofList_iff`). The counterexamples are written in the module headers. **No counterexample is known for a headline without apartness.** It is a domain restriction. | [hand] |
| Nonempty sequent (`Γ ≠ []`) | The criterion, sequentialisation, surjectivity, the model | `GShape.not_tree_nil`, `not_orth_dualWitFamily_nil`, `not_signTested_nil`, `not_isDefinableArrow_nil`. The empty cell net is correct vacuously. | [Lean main] |
| Zero defect (Z) | Theorem E, `signTest_iff_definable`, `isDefinableArrow_iff_pairing` | The fused star is admissible and sign-tested but not definable (`fusedStar_not_definable`) [Lean main]. The abstract witness is the ternary cell [hand]. RST's `✠₄` [derived]. | [Lean main], [hand], [derived] |
| (S1), (S2) and the tree (T) | Theorem E | The smallest witnesses of §4.1 | [hand] |
| Forests, opposite signs on links, polar cells | Conflict preservation | `ConflictPreservation.cycle_counterexample`, `sameSign_counterexample`, `unpolar_counterexample` | [Lean main] |
| Same atom and opposite signs | The atomic closure lemma | Exhaustive search (§6.1) | [computed] |
| Correctness | Closure of block fusion | The double-wire example (§6.1) | [hand] |
| `a ∈ dom U₁` and `b ∈ dom U₂` | Gluing, the ⊗ step of Theorem W | Without them the union is disconnected. | [hand] |
| Cut-free operands | `composition_static`, the static correspondence | Not a restriction: weak normalisation reaches the cut-free case. | [Lean main] |
| The decoration moves (M2) and (M3c) | G's kernel | Each is needed, and neither replaces the other, relative to the given generators. | [Lean main] |
| H1, relative orthogonality | The model's negation and par | In the two larger universes tried, ES2022's Def 5.14 fails at the axiom (`axiom_not_disjoint_all`, `joint_axiom_not_disjoint`, `wire_not_jointPar`). The header says this is no no-go result for other semantics. | [Lean main] |
| H2, a relocation basis | Atoms at other occurrences | The printed adapter of ES2022's Def 6.1 has no instance (`printed_adapter_fails`). **That the relocation basis itself is necessary is not shown.** | [Lean main] |
| H3, the linear base and one-class counting | Execution and the pole | **No necessity evidence.** It has an observational side effect: two-partner tests [hand]. The Girard check shows what it costs: no star reuse, hence no instantiation (§7.2, §11) [hand]. | — |
| H4, site rays | Linking only at equal sites, with plain payloads | **No necessity evidence.** The header calls it "an encoding choice". | — |
| Ray-injective execution | Every execution | A domain restriction. ES2022's Def 2.16 admits more diagrams, and the results do not cover them. | [reading] |
| No units | The language | Hughes, *Simple free star-autonomous categories and full coherence* (2012): (S1) fails at units [reading]. TS IV §2.4, p. 7: "1 and ⊥ are wrong, i.e., impossible"; §3.4, p. 12, replaces them by フ and ヲ [reading]. **No Lean necessity result.** | [reading] |
| Key and support bounds | Partition statements | Technical. Existence lemmas discharge them, for example `SitePartition.placed_keys_bounded`. | [Lean main] |
| `Classical.choice` | Throughout | Used, not claimed necessary. "Static" is not "constructive". | [Lean main] |

---

## 6. Negative results

### 6.1 Static correctness, cut elimination and composition

- **The tree condition fails at `Γ = []`.** There, a G-shaped constellation is never a tree with the switchings or with the family (`GShape.not_tree_nil`) [Lean main].
- **Theorem W's corollary for nets needs `Γ ≠ []`.** In the model this is `not_orth_dualWitFamily_nil` [Lean main]. In the generic library the argument is by hand [hand].
- **The decoration moves are needed** [Lean main].
  - `ReindexExample`: the two derivations have presentation-equivalent nets. No generic move relates them, and neither do the generic moves with (M2).
  - `RenameExample` behaves the same way, with (M3c) in place of (M2).
- **A2's decoding needs cells covering one apart placement.** Cells at atoms 0 and 1 can give the same stars. The adjustment needs length hypotheses, because `zip` truncates [hand, in the module header of `GProofIdentity`].
- **Each hypothesis of the atomic closure lemma is necessary** [computed].
  - With different atoms, the index condition breaks. With signs (+, +), polarity breaks. With signs (−, −), positivity breaks.
  - Exhaustive searches found no failure for dual cuts: 28,864 cuts over 2 atoms and 2 variables, up to 3 entries; and 54,848,880 cuts over 2 atoms and 3 variables, up to 4 entries.
- **Block fusion is not closed without correctness** [hand].
  - Two wires between the same two blocks merge a block with itself. Take `[(+,i,a) at w·π₁, (−,i,a) at w·π₂]` and `[(−,i,b) at v·π₁, (+,i,b) at v·π₂]`, joined at `π₁` and `π₂`. Everything is removed, and an empty block is neither polar nor holds a site.
  - Correctness excludes this: a block with leaves on both sides of a ⊗ makes a cycle in every switching.
- **Uniqueness of normal forms alone does not give `derivCompE`'s well-definedness.** It compares reducts of one derivation, while classes have many representatives. S = C together with the kernel does it (`derivCompE_mk`, `cutForm_reducts_equiv`) [Lean main].
- **Instantiating closure costs independence.** An expression such as `netCompP fuseClosed` carries route R-a's proof (§2.3). So the definitions keep closure as a parameter [computed].

### 6.2 The generic library

- **Conflict preservation fails** without the forest condition, with a link between two positive occurrences, or with a non-polar cell [Lean main].
- **Gluing needs its domain conditions** [hand].
- **Apartness in proof identity is shown necessary for two internal lemmas only.** No counterexample is given for `CellNets.CDeriv.cellsAt_perm_iff` without apartness [hand].

### 6.3 The model: observation, identity, equality [Lean main unless marked]

- **Admissibility is not a behaviour.** At `tensorPlacement i j` its biorthogonal is larger, and no family of tests cuts out exactly the admissible arrows (`admissible_biorthogonal_ne`, `not_exists_tests`).
- **Definability up to `~ps` is not observable.** No context built from the model's operations, and no test, separates the padded vehicle from the axiom vehicle (`paddedVehicle_context_iff`, `not_separatesDefinable`).
- **The identity law fails outside admissible arrows, and some objects have no left identity** (`identity_law_fails_morphism`, `no_left_identity_tensor`).
- **Admissible is not definable.** Some admissible arrows are not definable, and some admissible members interpret no derivation (`exists_admissible_not_definable`, `exists_admissible_not_interp`).
- **MIX fails on members.** `∅` is a test of both atoms, and alone the union has two classes. Nonzero defect excludes MIX-free derivations (`genericPairAt_not_par`, `not_mixFree_of_listDefect`).
- **The sign test's limits** (`not_signTested_nil`, `empty_polar_not_signTest`, `not_signTested_both`).
  - Nothing on `[]` passes it.
  - `∅` fails it at `⊢ Xᵢ^⊥`, so admissibility cannot be dropped from its conditions.
  - A formula and its dual never both have sign-tested members.
- **The quotient from `~ps` to `~E` is proper** (`clsE_not_injective`, `inclQ_not_surjective`).
- **The opposite signs cannot be left out of the shape** (`sameSign_not_definable`).
- **Address dependence, up to presentation** (`comp_address_dependent`, `not_frozenContraction_relocate`, `not_cut_relocate`).
- **The raw cut and the wired cut differ up to presentation, and agree up to `~ps`** (`raw_wired_not_equivalent`, `wiredCut_same_frozenCut`).
- **Star deletion is not closed in context** (`ProbeResidual.starDeletion_not_closed_context`) [Lean research].
- **The normalisation `N` does not preserve observational profiles** [hand].

### 6.4 The model against the sources [Lean main]

- **H1's evidence:** `axiom_not_disjoint_all`, `joint_axiom_not_disjoint` and `wire_not_jointPar`.
- **H2's evidence:** `printed_adapter_fails`.
- **The cut rule for arbitrary members fails as stated** (`naive_cut_fails`).
- **⊗ and ⅋ are not associative on arbitrary behaviours,** only on formulas (`tensor_not_assoc`, `par_not_assoc`).
- **Completeness fails without balance** (`negLeavesLinking_not_correctMLL`).
- **The link hypothesis of `execution_selectStable_equiv_contracted` is needed** (`selection_not_equivalent`).
- **No definable arrow lives on `[]`** (`not_isDefinableArrow_nil`).

### 6.5 Other settings, which delimit the classification

- **IG: binarity does not emerge** (σ*) [derived; computed].
- **RST and the model differ at positive degree.** RST has even degrees only, with charge 0. The model has every grade with `‖q‖₁ ≤ δ` and the parity condition [derived; the model's side is Lean research, unelaborated].
- **Girard IV for constants** [computed; hand].
  - `p ⅋ q ⅋ r` has exactly one correct generalised structure, `{p,q,r}`, of weight −1, so it is invisible.
  - `(p ⅋ q ⅋ r) ⊗ s` has exactly one, `{p,q,r},{s}`, under both bracketings. It has weight 0 and uses a unary link, which (S1) excludes.
- **Girard IV for variables, under the position-by-position reading.** Instantiation excludes every link except `(X, ∼X)` (§11) [hand; computed]. That the reading is Girard's for non-binary links is a [hypothesis].

---

## 7. Presupposed structure

### 7.1 What the language and the construction supply

These are given before any interaction.

| # | Presupposition | What it supplies | Evidence |
|---|---|---|---|
| P1 | **The formula language.** MLL formulas over indexed atoms, involutive duality, sequents as lists. | The leaves, `n` and `k⊗`, hence `δ`. The dual witness family. The charge. The members' sign at each literal. The shape of the canonical identity, one wire per leaf (`etaWires`). The connective rules of G. | `MLL.Formula` has exactly four constructors; `etaWires` [Lean main] |
| P2 | **Atom indices as constants in payloads** (H2). The basis is `Ωᵢ(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}`. | Atomic typing, the "same atom" half of (S2), and the charge | `mistyped_rejected`, `variableClasses_of_signTested` [Lean main] |
| P3 | **Addresses and sites.** Stable sites, apart placements, relative orthogonality (H1), the relocation basis (H2), site rays (H4). | Associativity at apart addresses, where Seiller needs disjoint carriers. Address independence up to `~ps`. | `wiredCut_assoc`, `wiredCut_independent`; `comp_address_dependent` [Lean main] |
| P4 | **The unification signature.** First-order terms, the constants, variables scoped to a star, principal unifiers (`hMGU`). | Variable sharing, hence copying arrows. Lone occurrences, hence atomic weakening. Payloads forced to be variables by colour tests. | `var_or_eq_of_unifiable` [Lean main] |
| P5 | **The execution.** Ray-injective correct saturated classes: ES2022's Def 2.27 reconstructed (Eng §49.16), not every diagram of ES2022's Def 2.16. | The classes that the pole counts | `LocalisedStellar.Core` [reading] |
| P6 | **The linear base** (H3). At most one partner per ray, bounded support, finitely many classes. | No star reuse in a diagram, hence no internal η-expansion and no instantiation of atoms (§7.2). It also acts as an observation, through the two-partner tests. | [hand], consistent with the contract text; no Lean statement |
| P7 | **Finiteness, apartness, nonempty sequents, no units** | The domains of almost every theorem | §5 |
| P8 | **The polarity of literals:** the members' sign, by H4 and the basis. | The two-sidedness that the sign test relies on | `placedSign` [Lean main] |
| P9 | **The static constructions.** G's rules and its thirteen reductions. The moves: exchange, commutations, G's decorations. Block fusion on blocks with variable classes. Danos–Regnier correctness as a definition (`CellNets.Correct`). | The definitions of composition, twice (`derivCompE`, `netCompP`); proof identity; the criterion as a theorem | §2, §3.1 [Lean main] |
| P10 | **The metatheory.** Lean with `propext`, `Quot.sound` and `Classical.choice`. | Non-constructive existence: weak normalisation by a chosen strategy, chosen reducts and fusions, quotients | §1.5 |

### 7.2 A consequence of P6: atoms cannot be instantiated in the model

In the localised model, substituting a formula for an atom changes the placement; it is not an interaction [hand]:
- a compound formula's tests live at sub-sites;
- rays link only at equal sites (H4);
- a ray has at most one partner (H3).

TS I's identity of any `A` is one star, `⟦p_A(x), p_∼A(x)⟧`, with sub-addresses in the term (TS I §3.2, p. 10) [reading]. Its tests react to it as to its η-expansion (§3.3, p. 10), by reusing the star at each sub-position (§4.1, p. 12) [reading]. H3 and H4 rule that mechanism out. So the atomic, η-expanded identity of the model is a presupposition of the construction.

TS IV A.1 adds that the instantiation tests "force the presence of a star `⟦∼A(x), A(x)⟧`" and are "not necessary": they fail on η-expanded identities (p. 23) [reading].

---

## 8. The classification, with a fourth category

### 8.1 Four categories

- **Emerges from interaction.** The structure is in no definition. It is derived from execution and orthogonality, once the selected observation and the presupposed language are fixed.
- **Selected by observation.** The structure is fixed by the choice of pole, tests or equality.
- **Presupposed by the mathematical language and construction.** The structure is given before any interaction (§7).
- **Established by correspondence.** The structure is:
  - **independently specified**: its definitions mention no interaction;
  - **operationally realised**: the interaction has its own construction of it;
  - **mathematically justified**: its closure and laws are derived under stated conditions, and theorems say that the interaction's construction agrees with the specified one.

  Composition is the case. Neither "emerges" nor "presupposed" alone describes it (§8.5).

### 8.2 Emerges

Each item emerges relative to the selected observation and the presupposed language named in its last column.

| # | What emerges | Evidence | Rests on |
|---|---|---|---|
| E1 | The cell count, `stars + missing leaves = k⊗ + 1` | `member_count` [Lean main] | the one-class pole; the formula's tests (U1) |
| E2 | Binary dual cells at degree 0. The definitions allow stars of any arity. | `theoremE_binary`, `theoremE_pairs` [Lean research]; `signTest_iff_definable` [Lean main] | the sign test (selected); (Z) presupposed (U2) |
| E3 | The correctness criterion. The definability characterisation contains no switching condition; orthogonality supplies it. | `isDefinableArrow_iff_pairing` [Lean main]. Independently and statically: `treeCondition_iff_correct` [Lean main]. | tests generated by the formula (U3) |
| E4 | Degree 0 up to `~E`, object by object: over a sequent of defect 0 the sector's arrows are the correct linkings, the cut-free MLL proof nets. Composition at degree 0 is EC2. | `linkingToErased_bijective`, `degreeZeroIso` [Lean main] | `~E` (selected) |
| E5 | Closure under the interaction's own cut, in every degree, with degrees adding: Girard IV's weight conservation, here. Exactly the degrees `d ≥ 0` are inhabited. | `signTested_wiredCut`, `defect_cut`, `signTestedHom_degree_iff` [Lean main] | acyclicity, through `ConflictPreservation.exists_good_star`; the abstract counterpart `polar_free_pair` needs its forest condition (`cycle_counterexample`) |
| E6 | The sector's syntax. The sign-tested members are characterised syntactically, and the axiom shapes of G are found. On objects: sign-tested arrows correspond to G-nets (A1), and G-nets to derivations up to the moves (A2, static). | `signTested_iff_variableSide_variableClasses`, `gnet_represents`, `GDeriv.net_correspondence_static` [Lean main] | G's connective rules are the language's (U9) |
| E7 | Which (defect, charge) grades are inhabited | `inhabited_iff`, `inD_iff_generated` [Lean research, unelaborated] | the grades are quantities of the language; their inhabitation emerges |
| E8 | The domain of the identity: a unit exactly on admissible arrows. `ker N` is the least unital congruence. | `comp_identity_iff`, `kerNorm_least`, `norm_structural` [Lean main] | the freezing policy and `~ps`, both selected (U6) |
| E9 | The raw cut is the wired cut, up to `~ps`. | `wiredCut_same_frozenCut` [Lean main] | addresses and apartness (P3) |
| E10 | Proofs are a behaviour, up to `~E`. | `definable_biorthogonal` [Lean main] | `~E` |
| E11 | MIX returns through axiom fusion, at 2 in degree per fused pair. | `genericPairAt_not_par`, `fusedStar_mem`, `gAxiom_fuse` [Lean main] | the pole and the count |

**Proof identity is not in this table.** The generic theorem is about the presupposed syntax (P9): its closure contains no stellar constant [computed]. What it shows for the classification is that G's kernel splits into two parts. The generic moves are independent of arity. The decoration moves come from the unification signature (P4).

### 8.3 Selected by observation

| # | Selection | What it selects | Evidence | Alternatives elsewhere |
|---|---|---|---|---|
| O1 | The pole: exactly one correct saturated class (H3) | `c = 1` and `β₁ = 0`: trees with the dual witness partitions, and no MIX on members | `placed_starPartition_orth`, `placed_test_oneClassTree`, `genericPairAt_not_par` [Lean main] | RST: some reduction reaches `✠₀`. IG: `στ` is one cycle, which allows genus. IG with measurement: MIX holds with wagers `≥ 0` [reading]. |
| O2 | The sign test: one test, with two constants | (S1) and opposite signs; with the index constants, (S2). It also forces admissibility. It is weak at positive degree: lone leaves and sharing survive. | `orthogonal_placedTest_iff_of_placed`, `isAdmissibleArrow_of_placedTest` [Lean main] | RST: orientations. Girard: cancelling ordeals (TS I §4.1), instantiation (TS IV §3.5). |
| O3 | Two notions of observation, two classes | Tests select behaviours. Composition with the identity selects admissibility. Admissibility is not a behaviour. | `admissible_biorthogonal_ne`, `not_exists_tests` [Lean main] | CCRW: copycat selects the receptive and courteous strategies [analogy] |
| O4 | The equality `~E` | An observationally sound congruence: `~E`-equivalent constellations pass the same tests, and still do in every context built from the model's operations. Completeness, that what no test or context separates is `~E`-equivalent, is open. Definability up to `~ps` is not observable. | `orthogonal_erasePlain_iff`, `orthogonal_context_iff` (`hMGU`), `paddedVehicle_context_iff` [Lean main]; completeness open | Ludics' incarnation, which erases what no test visits [analogy] |
| O5 | The presentation of the tests: switchings, witness partitions or organisations | Nothing, for the observation: the families are nested and have one orthogonal. Static correctness needs the families themselves. | Theorem W against the full family; on G-shaped constellations the switchings suffice (`switchingTreeCondition_iff_treeCondition`) [Lean main]. `W(C) ⊆ O_C` and `W(C)^⊥ = O_C^⊥` [hand]; up to 7 leaves, no failure [computed]. | Acclavio–Maieli's organisations; Danos–Regnier |
| O6 | The residual policy: freezing | The categorical structure is the same among closed, staged, star-local policies. Star deletion is not closed. | [hand]; `starDeletion_not_closed_context` [Lean research] | Seiller deletes, but needs disjoint carriers. |
| O7 | Degree 0 | Open: whether a pass/fail test of the model selects it without encoding the count. A test that rejects every member of positive defect would only encode the count [hand], but no class of tests has been quantified over. | open | Girard IV: the weighed truth judgment, visibility (§3.6, p. 13). Under the reading of §11, Girard's instantiation selects it by pass/fail tests [hand; computed]. |

O5's "the switchings suffice" holds among the three families compared, in the stated domain. It is not a claim of global minimality. O7 is open for the model, which lacks instantiation (§7.2).

### 8.4 Presupposed

P1–P10 of §7.

### 8.5 Established by correspondence

#### EC1. Composition of G-proofs and G-nets

| Part | Its status | Lean | Conditions |
|---|---|---|---|
| **The definitions** | Presupposed (P9): syntactic cut elimination and block fusion | `derivCompE` on `DerivE` (§2.3); `netCompP` on `NetP`, with closure as the parameter `hC` [Lean main] | none for `derivCompE`; `netCompP` takes `hC` |
| **The executed composite** | Operationally realised by stellar execution | `GNet.comp`, and `netCompE` on `NetE` [Lean main] | `hMGU`; apartness |
| **Closure and the laws** | Derived under the stated conditions | Closure by route R-a, through sequentialisation and Theorem W: `GNet.fuseBlocks_gnet`, `fuseClosed`, `actClosed`. The laws statically, from `fusionLaws`: `netP_rightStarUnits`, and `derivArrows_rightStarUnits` through `derivIsoS`. That `derivCompE` does not depend on its chosen representatives is `derivCompE_mk`, proved through the static net and A2's kernel [Lean main]. | no `hMGU`; closure is a parameter of the laws |
| **The agreement theorems** | Proved, not built in | S = C: `steps_cutForm_net`, `composition_static`, `derivToNetS_derivCompE`, `derivIsoS` [Lean main]. C = E and S = E: `CompositionExecution.fuseBlocks_presents_wiredCut` and its instances, `netCompP_eq_netCompE`, `netActP_eq_netActE`, `netIdentP_eq_netIdentE`, `netIsoPE`, `composition_execution`, `interpD_derivCompE`, `interpE_derivCompE`, `derivHomIsoS`, `derivHomIsoS_toFun` [Lean main]. Every reduction preserves the interpretation: `GDeriv.Steps.interp` [Lean main]. | S = C: none. C = E and S = E: the explicit premise `hMGU`. |

**Why this is a category of its own.**
- **It is not "emerges".** Both compositions are defined without any interaction: `derivCompE` by reductions, `netCompP` by fusion. Execution's definition mentions neither, and theirs mention no execution (§2.6) [computed].
- **It is not merely "presupposed".** The interaction computes the composite with its own operation, the wired cut, without being given the static compositions. That it computes them is a theorem (C = E, S = E), not a consequence of a definition.
- **The substance of the agreement is the independence of the three definitions.** A composition defined by reconstruction from the interpretation, as the research record `compD` is, would make S = E true by construction. Neither composition here is so defined.
- **The four parts have different statuses, and the report keeps them apart.** The definitions are presupposed. The executed composite is realised. Closure and the laws are derived: closure under Theorem W and through sequentialisation, the laws statically from the laws of fusion. Agreement is proved, with `hMGU` where something executes.

**What still emerges about composition.**
- The sign-tested sector is closed under the interaction's own cut, in every degree (E5). This holds for all sign-tested members, not only G-nets, and its proof uses no G.
- Composition with the identity selects admissibility (O3).

These are results about the interaction itself, and they stay in their categories.

**Relativity.**
- The agreement is a conditional compositional correspondence in the localised stellar model. It needs `hMGU`, an explicit premise that the bridge proves outside the libraries' import boundary (§1.4). It also needs the contract H1–H4, which is presupposed.
- It concerns this model's three compositions. It is not a composition theorem for arbitrary regimes.
- For derivations it inherits the main library's MLL+MIX sequentialisation, through the interpretation (§2.4).
- S = C needs nothing.

#### EC2. Composition at degree 0

| Part | Its status | Lean | Conditions |
|---|---|---|---|
| **The definition** | Presupposed: a static composition of linkings | `IsComposedLinking`, through `ComposesThrough`, which contracts signed-site pairs at the two signs of one site (`PairReduces`). Its closure has 223 constants, with no execution, wired cut, frozen contraction or unification constant; its one "contract" is the combinatorial step `PairStep.contract` [computed]. | none |
| **The executed composite** | Operationally realised | the executed composite of the sign-tested arrows up to `~E`, `homCompE` [Lean main] | `hMGU` |
| **Closure and the laws** | Derived **with `hMGU`** | The composed linking exists, is correct and is unique up to the order and orientation of its pairs: `exists_composedLinking`, `IsComposedLinking.isCorrectLinking`, `IsComposedLinking.unique`, each taking `hMGU`. No static laws of composed linkings are stated. The laws at degree 0 are those of the executed composite (`degreeZeroIso`, `hMGU`) [Lean main]. | `hMGU` |
| **The agreement theorem** | Proved | The composite of the classes of two correct linkings is the class of their composed linking: `linkingToErased_comp`, from `wiredCut_presents_composed` [Lean main] | `hMGU` |

So EC2 meets the first two conditions fully: the definition is independent, and the interaction realises the composite. It meets the third only in part. An agreement theorem connects the definition to execution, but existence, correctness and uniqueness of the composed linking are proved only with `hMGU`, and no static laws of linkings are stated. EC2 belongs to this category with that limitation.

### 8.6 Uncertain classifications

- **U1. The count and the tree.** They emerge from orthogonality, relative to tests generated by the formula language. Classify them as emerging relative to the presupposed tests.
- **U2. (Z), zero defect.**
  - In Theorem E it is presupposed: a hypothesis on the sequent.
  - In Girard IV the same quantity is a selected truth criterion, visibility [reading].
  - Under the position-by-position reading, Girard's instantiation, a pass/fail second-order observation, forces `δ = 0` by itself (§11) [hand; computed]. That the reading is Girard's for non-binary links is a [hypothesis].
  - So the "presupposed" status of (Z) in the model is tied to P6, which excludes instantiation [hypothesis].
- **U3. Danos–Regnier correctness.**
  - It emerges from the model's orthogonality (E3). In TS I it is the usine, given in advance. It is also a static theorem of the presupposed combinatorics (§2.1).
  - It therefore has the shape of the fourth category: a presupposed definition (`CellNets.Correct`), a route through the interaction, and theorems that they agree.
  - It stays in E3 here, because the model's characterisation of definability states no switching condition, and orthogonality supplies the criterion. Whether to list it beside composition is open.
- **U4. The linear base.** It is presupposed (P6), but it does observational work: the two-partner tests, and the exclusion of reuse. That exclusion is exactly what removes Girard's instantiation mechanism [hand].
- **U5. Polarity.** It is presupposed here (P8). In TS I it is selected: the consistent choice per variable is part of the implicit `∀X` [reading].
- **U6. The residual policy.** It is selected, but the quotient category does not depend on it [hand].
- **U7. Atomic weakening at positive degree.** It is mixed: the substrate's lone occurrences (P4), admitted by a weak local test (O2). Girard's instantiation excludes it under the reading of §11, since `(X, X, ∼X)` fails at `X := フ⊗フ` [computed, under the reading].
- **U8. Duality, (S2).** It splits. "Same atom" is presupposed (P2), and "opposite sign" is selected (O2). Under Girard's instantiation both halves would be selected [reading; hand].
- **U9. "G was found, not put in."** The sector emerges. G is a presentation of it, and its connective rules are the language's. The fair claim is that the axiom shapes and the structural content were found, and the connective rules were not.
  - The correspondence between G and G-nets is static (§2.1).
  - G's proof identity is the generic layer plus two decoration moves, each needed relative to the given generators.

---

## 9. One identity, and the structural rules by source

### 9.1 The identity

**The setting.**
- `X` is the set of leaves of a cut-free sequent, with `n = |X|` and `k⊗` tensors.
- `P` is a cell partition of `X`. An uncovered leaf counts as a singleton, so `E(P)` below may be negative: a singleton contributes −1.
- `Q` is a switching or witness partition, with `|Q| = n − k⊗`.
- `G(P, Q)` is the bipartite multigraph with one vertex per block and one edge per leaf. It has `c` components and cycle rank `β₁`.
- The weight is `w(R) = 2|R| − n`, Girard IV's weight (p. 10).

**The identity** [hand]. It is Euler's `V − E = c − β₁` on `G(P, Q)`, multiplied by 2:

```text
w(P) + w(Q) = 2(c − β₁)        equivalently        δ = E(P) + 2(c − 1) − 2β₁
```

Here `w(Q) = δ + 2`, and `E(P) = −w(P) = Σ_p (|p| − 2)` is the excess of the cells. On correct structures (`c = 1`, `β₁ = 0`), Girard's `n + m − N = 1` (TS IV p. 10) is the same equation [reading].

**Two statements, kept apart.**
- **The total-partition identity** above is an Euler count. It holds for every partition, with `E(P)` of either sign.
- **The model's covered star sum** is a theorem about colour-tested members [Lean main]. For a member of a nonempty apart placement that passes a colour test, every leaf is held once, every star holds at least two leaves, and `δ = Σ (held leaves − 2)` over the stars (`defect_eq_starSum`, `defect_nonneg`).
- **For general members** only the count holds (`member_count`).

| Term | Fixed by | Source |
|---|---|---|
| `δ`, through `n` and `k⊗` | the sequent | presupposed (P1) |
| `c` | the pole's additivity over components | selected |
| `β₁` | the correctness notion: whether forests are forced | selected |
| `\|p\| ≥ 2` for every cell, (S1) | the local test: a colour test supplies it. It implies `E(P) ≥ 0`, and is strictly stronger (§9.3). | selected |
| the cells themselves | what remains | emerges |

**In Lean** there is only its tree case (`SitePartition.tree_count`) and the model's member form (`defect_eq_starSum`). No Lean statement mentions `c` and `β₁`.

### 9.2 Instances

| Setting | `c` | `β₁` | Consequence | Evidence |
|---|---|---|---|---|
| The model's colour-tested members of nonempty apart placements | 1 | 0 | `δ = E(P)`, every star holding at least two leaves, so `δ ≥ 0`. `δ = 0` forces binary cells [hand, from these]; `δ > 0` is carried by generalised axioms. Dual pairs need the sign test and the basis (§9.3). | `defect_eq_starSum`, `defect_nonneg` [Lean main]; `theoremE_binary` [Lean research] |
| RST, basis **1** | 1 | 0 | The same count, `k⊗ + 1` | Theorem Z [derived] |
| IG, permutations | 1 | `2g` | `δ = E − 4g`. At `δ = 0` and genus 1, `E = 4`: σ* is one 6-cell. | [derived] |
| MLL+MIX | `c` | 0 | `δ = 2(c − 1)`, with binary cells | [hand] |
| Units (Hughes) | 1 | 0 | `E = #⊥ − #1`, so (S1) fails at units | [reading] |
| Girard IV §3.3 | 1 | 0 | Visible, `w(P) ≥ 0`, means `δ ≤ 0` on correct structures. | [reading] |
| Girard IV §3.5, under the reading of §11 | 1 | 0 | Instantiation forces `δ = 0` and `E = 0` together. | [hand; computed] |

### 9.3 What the identity explains, and what it does not

**At degree 0, binary cells are forced, and the dual pairs come from two further sources** [hand]:
- the language sets `δ = 0`;
- the pole sets `c = 1`;
- correctness sets `β₁ = 0`;
- a colour test sets `|p| ≥ 2` for every cell (S1).

With the covered star sum `δ = E(P)` and (S1) cell by cell, `δ = 0` gives binary cells.
- **The scalar condition `E(P) ≥ 0` would not suffice.** The admissible arrow `coveringArrow` at `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` has a three-leaf star and a unary star, with `δ = 0` and `E = 0`, and it is not binary (`coveringArrow_isAdmissibleArrow`) [Lean main].
- **The dual pairs.** The sign test supplies opposite signs, and the indexed basis supplies same-atom typing (P2). Together they make the binary cells dual pairs (S2).
- **Arithmetic alone does not force MLL.**

Beyond degree 0, among colour-tested members, only `E` can absorb a positive defect, so the positive degrees *must* be carried by generalised axioms. That is the arithmetic reason G appears [hand]. Under a forest pole the defect could instead be carried by components (MIX). Under IG's pole it could be cancelled by cycles.

**What it does not explain.** The identity says nothing about identities, equalities and observability: E8–E10, O3 and O4 are classified on their own. It also says nothing about composition (§8.5).

### 9.4 Structural rules, by source

| Rule or shape | In the localised model | Its source | Other instances |
|---|---|---|---|
| Exchange | Free. Stars are unordered, and the exchange moves of proof identity are generic: Theorem X, Fact C [Lean main]. | Presupposed: a commutative observation | IG's single-cycle pole sees cyclic orders [derived]. Noncommutative execution gives Lambek-style structure (Gastaldi, Jarvis, Seiller and Terilla, arXiv 2606.03369) [reading]. |
| MIX by disconnection | Excluded on members | The pole's additivity (O1) | IG with measurement: holds with wagers `≥ 0`, fails for proper behaviours [reading] |
| MIX by axiom fusion | Admissible in G, at +2 in degree per fused pair [Lean main] | The interaction's fusion and the count | RST: `✠₄` in every exact basis [derived]. **Girard's instantiation, under the reading of §11: excluded** [hand; computed]. |
| Atomic weakening | +1 in degree per lone leaf; the charge changes. | Lone occurrences (P4), and a local test that asks for one pair (O2) | RST: none, charge 0 [derived]. Girard: `(X, X, ∼X)` is a "practical joke", and it fails under the reading [reading; computed]. |
| Copying (sharing) | Arrows distinct from weakening, with the same provability | The unification signature; at most one positive entry per variable class | None in RST, whose nets have no variables |
| Binarity | `δ = 0` with (S1) | The count (language) and the local test (selected) | RST's Theorem Z [derived]. Girard: instantiation alone, under the reading [hand; computed]. Loader, Abramsky–Jagadeesan, Schalk–Steele (uniformity) [reading]. |
| Units | Absent | The language's scope | Hughes: (S1) fails at units. TS IV: "wrong" (§2.4, p. 7), replaced by フ and ヲ (§3.4, p. 12) [reading]. |

---

## 10. Precedents and novelty

| Result | Precedent | What the phase adds |
|---|---|---|
| Generalised axioms, the Euler count, the weight, cut as block fusion | Girard IV §3.3, pp. 10–11 [reading] | Proofs in Lean. Positive degree read as a degree with a logic (G, the graded `∗`-polycategory, the charge), where Girard calls it invisible. Block fusion with laws, proved to agree with cut elimination and execution. |
| The weight with objective and subjective atoms | Girard IV §§3.4 and 3.6, pp. 11–13: a subjective axiom weighs `−k`, and visibility weighs the stars that a test exposes [reading] | The identity of §9 matches Girard's weight for objective constants only. |
| Binary dual links from instantiation | Girard IV §3.5, p. 12, stated without proof; TS I §4.1, pp. 11–12, cancelling ordeals; Eng §69.25, p. 328, dual linking as second order [reading] | Theorem E: a local test that does not force binarity by itself, plus zero defect, each hypothesis necessary. And a proof of Girard's claim under the position-by-position reading, fused pairs included (§11); the reading is Girard's for binary links, and a hypothesis otherwise. |
| Correctness as partition orthogonality | Danos–Regnier 1989 (not accessible); Acclavio–Maieli, CSL 2020 (organisations); RST, Theorem 40 [reading] | Theorem W in derivation-indexed form, for any arity, at every apart placement. `W(C)` generates `O_C` [hand]. Static correctness for G. |
| Proofs identified modulo commutations | Van Glabbeek and Hughes (MALL⁻) [reading] | A generic form for any cell signature, with a Coxeter exchange layer, and G's decoration moves shown needed |
| Sequentialisation | Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, arXiv 2603.03262 | Formalised, and used for G |
| Relative orthogonality (H1) | Seiller, *Interaction graphs: multiplicatives*, Defs 20–26 [reading in the Core header] | A precedent, not a correspondence |
| Binarity at zero defect in another model | RST [derived: Theorem Z is a proof in RST's terms] | A second, independent instance, and `✠₄` showing that (Z) is needed |
| Cut elimination with arbitrary links | Girard IV §3.3, p. 11: normalising a cut fuses two links, for constants, without variables and without proof [reading] | The variable classes of G's axioms, their merging along the cut, and the proof that the merge stays in G (`gAxiom_cutMerge`) |

**What is not claimed as new.** The count for total partitions is classical (Danos–Regnier; Acclavio–Maieli). Proof identity for MLL is van Glabbeek and Hughes's theorem in another form. Sequentialisation follows its source. The novelty is in the derivation-indexed and generalised forms, the necessity witnesses, the graded reading of positive degree, and the three independent compositions with their agreement theorems.

---

## 11. The Girard check

### 11.1 The claim, and what the sources leave open

**Girard's setting** [reading].
- TS IV §3.3, p. 10, works with MLL formulas over literals and "arbitrary links (p1, …, pk), with k > 0". A structure is a partition of the leaves. "The usual correctness criterion is applied", each link being "seen as a vertex with edges p1, …, pk".
- TS IV §3.5, p. 12: the restriction to the links `(X, ∼X)` "can be derived from closure under instanciation: the net should remain correct when we replace its variables with independent propositions".
  - The three values per variable are `X := フ` with `∼X := フ`; `X := フ⊗フ` with `∼X := フ⅋フ`; and `X := フ⅋フ` with `∼X := フ⊗フ`.
  - "This excludes all possible practical jokes, e.g., (X), (X,Y), (X,X), (X,X,∼X)." No proof is given.
- TS IV A.1, p. 23: the three instantiations "force the presence of a star `⟦∼A(x), A(x)⟧`", and "These tests are not necessary": they fail on η-expanded identities.

**What the sources leave open.** A compound value turns each occurrence into two leaves, so a link must be re-expressed on the new leaves. TS IV does not say how [reading: pp. 10, 12, 23].

### 11.2 The reading R: position by position

- A link all of whose occurrences receive compound values becomes two links of the same arity: one on the left フ-leaves, and one on the right.
- A link that mixes フ and compound occurrences is left undefined. That case is never needed: only instantiations in which every variable is compound are used for exclusions.

### 11.3 The combinatorial theorem under R [hand; computed, exhaustive up to 6 leaves]

> **Theorem.** Under R, for a Danos–Regnier-correct generalised structure on an MLL sequent over variables, the following are equivalent:
> - (a) it stays correct under every instantiation in which every variable receives a compound value;
> - (b) it stays correct under every instantiation for which R is defined;
> - (c) each of its links is a binary dual link `(v, ∼v)`.
>
> Moreover, (a) forces `δ = 0` and charge 0 for every variable.

**The proof** [hand]. (b) gives (a) trivially. Steps 1–5 give (c) from (a), and step 6 gives (b) from (c).
1. **The count.** Take a correct structure with `N` leaves, `k⊗` tensors and `|P| = k⊗ + 1` links. Give every variable a compound value. Then:
   - the leaves double, `N' = 2N`;
   - the links double, `|P'| = 2|P|`;
   - `k⊗' = k⊗ + t`, where `t` counts the occurrences that become ⊗.

   Correctness needs `|P'| = k⊗' + 1`, so `t = |P|`.
2. **Charge and defect.** Flip one variable `v` from `フ⊗フ` to `フ⅋フ`. This changes `t` by `m_v − p_v`, where `p_v` and `m_v` count the positive and negative occurrences of `v`. So `p_v = m_v` for every variable: charge 0. Then `t = N/2`, so `N = 2|P| = 2(k⊗ + 1)`, that is, `δ = 0`.
3. **No unary link.** A unary link at an occurrence becomes two unary links, at the occurrence's two new leaves, which sit under one connective. Take the value that makes that connective a ⅋. The switching that separates the two leaves isolates one of them, and the graph is disconnected.
4. **Every link is binary.** On correct structures `δ = Σ(|p| − 2)`. With no unary link and `δ = 0`, every link is binary.
5. **Every binary link is dual.** A binary link that is not `(v, ∼v)` has an assignment that makes both of its occurrences ⊗. Its two copies then join the same two ⊗-components, which is a cycle.
6. **The converse.** With binary dual links, every defined instantiation, mixed ones included, is an η-expansion, so the structure stays correct.

**Consequences under R** [hand; computed].
- It excludes Girard's four "practical jokes", `(X)`, `(X, Y)`, `(X, X)` and `(X, X, ∼X)`.
- It excludes both fused pairs, `(X, ∼X, Y, ∼Y)` and `(X, ∼X, X, ∼X)`.
- (Z) is a consequence of instantiation, not a hypothesis.

**The computation** [computed].
- It is exhaustive over every forest shape with at most 6 leaves (393 shapes), every Danos–Regnier-correct partition (3,240 pairs of shape and partition), and every labelling by literals up to renaming and sign flips: **4,463,358 structures**.
- 3,297 survive every all-compound instantiation. **They are exactly the binary dual ones, and every binary dual one survives every defined instantiation.** There is no counterexample.
- The nine example links agree with the hand verdicts, and so do Girard's p. 11 examples for constants.

### 11.4 How much the theorem depends on R's details [hand; computed]

These are variants of the reading, checked combinatorially. They say nothing about which variant Girard meant.
- **The pairing does not matter.** Which right leaf goes with which left leaf is irrelevant. Each leaf lies in exactly one link, and ⊗ and ⅋ are commutative for Danos–Regnier [hand; computed, every pairing, up to 4 leaves].
- **Splitting a link by variable classes gives the same equivalence** [computed, up to 6 leaves]. It excludes the fused pair by disconnection instead of a cycle.
- **The fused pair `(X, ∼X, Y, ∼Y)` survives `X, Y := フ⊗フ` only under a convention that treats the two positions differently** [hand; computed].
  - At `X, Y := フ⊗フ`, a correct partition of the eight new leaves has three blocks, and no block may hold both leaves of a ⊗-occurrence.
  - Suppose the partition is unchanged when left and right are swapped. If all three blocks are fixed by the swap, `X_L` and `X_R` share a block. Otherwise one block is fixed and two are exchanged. The fixed block holds no leaf of a ⊗-occurrence, so the two exchanged blocks each meet both ⊗-components, which closes a cycle. Either way the partition is incorrect.
  - By brute force, 324 of the 4,140 partitions of the eight leaves are correct, and none is symmetric [computed].
  - The asymmetric partition, with one 4-link on the left leaves and two binary links on the right, is correct [computed].

### 11.5 Is R Girard's reading?

- **For binary links: yes, by TS I's own mechanism** [reading: TS I pp. 10, 12].
  - In §4.1 a cancelling ordeal puts a star `⟦q_A(l·x), q_A(r·x)⟧` on each selected occurrence. Girard's proof that X/X links are incorrect builds a diagram that "actualis[es] into `⟦q_B(r·x)/q_B(r·x)⟧`", the "vicious circle".
  - That diagram uses the identity star `⟦p_A(x), p_B(x)⟧` twice, once at `l·x` and once at `r·x`. This is the position-by-position action, obtained by reusing one star with a shared variable.
  - §3.3 (p. 10: "our ordeals will react in the same way to a general identity link … and its η-expansion") and §4.1 (p. 12: "General links can be reduced — since the approach is insensitive to η-expansion — to links between a literal and a compound formula") fit it.
  - TS I has binary identity links only.
- **For links of arity other than 2: a [hypothesis].**
  - TS IV applies instantiation to non-binary links: its list includes `(X)` and `(X, X, ∼X)`.
  - TS IV §3.3 refers its k-ary links forward to §3.5, and §3.5 says the instantiation "can take the form of a switching (already presented in [4] …)". Reference [4] is TS I, which treats binary links only.
  - A.1 is consistent with R and does not decide it for k-ary links.
- **The strength of the combinatorial evidence does not bear on the attribution.** §11.3 shows what R implies. It does not show that R is what Girard meant, and this report does not upgrade the attribution on its account.
- **A second argument has the same status** [hand, conditional]. Suppose a k-ary link is one reusable star in TS I's mechanism. Then cancelling ordeals give the same verdict on every link with at least two occurrences:
  - a link fails as soon as one selection marks two of its occurrences, and the star reused at `l·x` and `r·x` closes the cycle of Girard's X/X example;
  - any link with three or more occurrences has two that one selection marks together, so among binary links only `(X, ∼X)` escapes.

  For `(X)`, the verdict depends on whether TS I counts a closed diagram as success. The premise is itself a reading of TS I beyond its binary links, so the argument carries the same [hypothesis].

### 11.6 What follows, and what does not

**What follows.**
- For binary links the reading is TS I's, so the exclusion of `(X, Y)` and `(X, X)` is supported as Girard's claim [reading; hand; computed].
- For `(X)`, `(X, X, ∼X)` and the 4-ary fused pairs, the exclusion is a theorem under R [hand; computed], and an exclusion by Girard's mechanism only under the [hypothesis] that R is his reading.
- For variables, under R, Girard's weight is not needed to exclude fused pairs: instantiation alone does it [hand; computed].

**What does not follow.**
- It does not follow that Girard intended fused pairs to be excluded. His list is introduced by "e.g.".
- For constants (フ-links) instantiation does not apply. TS IV's only criterion there is visibility, weight `≥ 0`. A fused link weighs −2, so it is invisible unless unary links, of weight +1 each, compensate it, as in `(p ⅋ q ⅋ r) ⊗ s` (§6.5) [reading; computed]. There the weight limits fused links, but does not exclude them.
- The localised model realises neither mechanism. H3 and H4 exclude the star reuse that Girard's mechanism needs [hand, consistent with the contract text; no Lean statement], and the model has no daimon.

### 11.7 The difference from RST, and Conjecture P by mechanism

**Conjecture P, as first stated** [hypothesis]. Under a polymorphic observation the inhabited grades shrink to `{q = 0, δ even}`. Atomic weakening disappears, MIX by fusion survives, and the count still singles out MLL.

**Two mechanisms pull in different directions.**
- Under R, Girard's instantiation gives the grades `{(0, 0)}`. Axiom fusion dies too, and (Z) is derivable [hand; computed; the attribution is the hypothesis of §11.5].
- In RST, `✠₄` at `⊢ X, X⊥, Y, Y⊥` belongs to every exact basis (Prop Z′) [derived]. Fusion survives.

**A possible explanation** [hypothesis].
- RST's orthogonality asks for *some* reduction to `✠₀` (Def 42 and its footnote) [reading].
- In the proof of Prop Z′, the daimon carries its context `(p₃, p₄)` through the interaction at `p₁, p₂`, and only then meets the tests at `p₃, p₄` [derived]. The existential choice of reduction lets the daimon treat its two pairs one after the other, which is an asymmetric split.
- Under R, a link splits the same way at both positions, and every instantiation must succeed. TS I's strong normalisation likewise excludes every diagram with a vicious circle.
- The asymmetric partition of §11.4 is correct, which is consistent with this explanation. The partition is [computed]; the explanation is a [hypothesis].

**So Conjecture P splits by mechanism** [hypothesis].
- **P_inst.** Under instantiation that duplicates links position by position, the inhabited grades are `{(0, 0)}`. Binarity at degree 0 is then forced by observation alone, and (Z) becomes derivable.
- **P_basis.** Under an observation that varies the interpretation of atoms and accepts some successful interaction, as RST's exact bases do, the grades are `{q = 0, δ even}`, and axiom fusion survives.

Both may hold, in different settings. §12.4 records what follows from each outcome.

---

## 12. The next phase, as decided

### 12.1 The central question

**Which logical structures are determined by the conditions imposed on interaction and observation?** The question is not how to realise a logic specified in advance.

This phase is one data point. Under the linear base, the one-class pole, the sign test and the equality `~E`, the degree-0 sector is MLL, and the positive degrees carry the calculus G.

### 12.2 The plan, approved in reviews 16 to 18

- **Status.** The plan was approved with amendments, and it starts when this phase closes. Its record is on #58 (Appendix A.7).
- **What D1 asks.** It investigates which logical structures a regime selects. It does not implement a preselected logic.
- **Regimes.** A regime fixes seven conditions, and the phase studies two outcomes as determined by them.

| Kind | Dimension | Role, and the choices compared |
|---|---|---|
| condition | Interaction | How objects interact: the linear base (H3, H4); star reuse with payload addressing |
| condition | Test generation | Which experiments exist: the formula's tests, with a local test (none, (S1), (S1)+(S2), linear variables) |
| condition | Quantification over tests | Which of the experiments an object must pass |
| condition | Pole | What counts as success, as a condition on `G(P, Q)`: tree; forest; connected unicyclic; total cycle rank one; cycle rank at most one |
| condition | Observation | How a result is read: pass/fail; measured, which is a separate regime only where the measurement changes acceptance or observable equality; order-sensitive |
| condition | Equality | Which objects are identified: `~ps`, `~E`, contextual or observational equality |
| condition | Polymorphism | How atoms are interpreted: not at all; position-by-position instantiation (P_inst); exact bases (P_basis) |
| outcome | Composition | Five entries: well-definedness, closure, identities, associativity, operational agreement |
| outcome | Structural rules | Admissible, necessary or impossible, classified on arrows and operations, not only on provability |

- **Dependence.** The conditions are not assumed independent. Which of them constrain or imply others is part of the research.
- **Composition.** Block fusion is the reference composition for regimes over compatible objects, that is, blocks of leaves at apart placements.
  - This phase proves its laws on blocks with no hypothesis. It proves closure, units, associativity and agreement only for the current regime (§2.3, §2.4). It is not a composition theorem for arbitrary regimes.
  - For another regime, two things must be shown again: that the regime's equality is a congruence for fusion, and that the side conditions of F2 and F3 hold.

### 12.3 The first milestone

1. **M3 comes first: the reference rows.** They are separated wherever domains or properties differ:
   - the broad member sector;
   - admissible arrows, up to `~ps`;
   - sign-tested arrows, up to `~E`;
   - G-nets.

   For example, E8's identity obstruction belongs to the broad sector, not to `NetP`.
2. **M5, prior research, starts with M3.**
3. **D1** consists of M1 and M2.
   - **M1: abstract regimes,** organised by the identity of §9. It seeks theorems about families of regimes. Finite computations look for patterns and counterexamples; they are not the result.
   - **M2: stellar sub-sectors,** with no lone leaf, no copying, or linear variables.
     - **The tests must be independently defined.** M2 asks whether a test of the regime separates `[+x, −x, +y, −y]` from `[+x, −x, +y, −z]`, and whether the linear sector is biorthogonally closed. Imposing linearity syntactically proves nothing.
     - **Separation needs variables.** The two stars have the same cells, so no pole defined on `G(P, Q)` alone separates them [hand].
     - **The linear sub-sector is strictly smaller** than the part with charge 0 and even degree, but has the same grade profile [hand]. So it is compared with RST on four separate claims: inhabited grades, provable conclusions, objects and composition.
4. **D2: M4,** by hand and reading only, with no new execution system.
   - **D2's question.** Can interaction replace the presuppositions that carry atomic typing and duality? These are the indexed atom constants (P2) and the atomic, η-expanded identity (P1, P6).
   - **The Girard check sharpens it.** The question is which polymorphic mechanism a stellar setting can realise, and whether that mechanism keeps one-class trees. The localised model realises neither P_inst nor P_basis (§11.6) [hand].
   - **What M4 investigates:**
     - a self-dual located behaviour, with the notion of self-duality fixed first;
     - candidate changes to the model, each with the obstruction it removes;
     - star reuse and payload addressing, as a theoretical question: can H3 and H4 be relaxed without destroying what motivated them?
   - **The two smallest test sequents** are `⊢ X, X⊥, X` (degree 1, charge 1: the lone-leaf star) and `⊢ X, X⊥, Y, Y⊥` (degree 2, charge 0: the fused star).
     - Under P_inst both stars are predicted to die. Under P_basis the lone-leaf star dies and the fused star survives.
     - These are predictions, not triggers [hypothesis].
5. **D1 and D2 carry comparable weight.**

### 12.4 Evidence and switch rules

**Evidence statuses.**
- **Established:** a general proof, with a construction where existence is claimed.
- **Refuted:** a counterexample to a universal prediction, or an impossibility theorem over a stated class of realisations.
- **Open:** no construction found, or only a failed candidate.
- **Inconclusive:** insufficient evidence.

**Standards.**
- Universal claims need general arguments. Finite checks support an investigation, but never activate a positive switch.
- For grade profiles, necessity and realisability are proved separately, over a stated domain.
- Two settings are required only for claims that generalise across regimes.
- Each result is classified by the strongest level it reaches: realisation, characterisation or emergence.

**The switch rules.**

| Rule | Trigger | Consequence |
|---|---|---|
| L1 | Within the regimes examined, listed by name, every difference found is one of provability only. Established in two settings. | Deprioritise the local axis; D2 becomes primary. This is a decision about effort, not an equivalence claim. |
| L2 | Established: some sub-sector is a behaviour cut out by tests, closed under cut, and its calculus differs from G's on arrows | A Lean probe for that regime, on a new research branch, with fusion as its composition only once its five composition entries are checked |
| P_inst | Established: a stellar realisation of position-by-position instantiation that keeps one-class trees, with inhabited grades exactly `{(0, 0)}`. The combinatorial check of §11 does not count. | Investigate instantiation as a mechanism that selects binary dual cells |
| P_basis | Established: a stellar realisation of an exact-basis observation that keeps one-class trees, with inhabited grades exactly `{q = 0, δ even}` | Investigate polymorphic regimes in which generalised axioms survive |

**Combining P_inst and P_basis.** Both are existential hypotheses, so a failed candidate leaves them open.
- **Both Established:** classify the mechanisms.
- **Exactly one Established:** follow its consequence.
- **Both Refuted,** each by an impossibility theorem over a stated class: reconsider the link between polymorphism and structural restrictions.
- **Otherwise:** the milestone is inconclusive for D2, and its review decides.

Throughout, the combinatorial theorem of §11.3 stays apart from the hypothesis that its reading is Girard's.

### 12.5 D3 and D4 keep their status

- **D3, types and judgments without the formula language, is deferred.** Removing formulas before atoms and substitution are understood would mostly rediscover partition types.
- **D4, an axiomatic theory of interaction and observation, is not a direction of its own.** Its axioms are by-products of D1's comparison.

### 12.6 What this phase hands on

- **The identity of §9**, as the candidate dictionary between regimes and shapes [hand].
- **Theorem E** in the abstract [Lean research], **conflict preservation**, which needs forests [Lean main], **G and the charge grading** [Lean main; the grade characterisation is Lean research], and **sequentialisation** for trees [Lean main].
- **Static composition as a reference.**
  - Block fusion and its laws hold with no hypothesis and with no correctness assumption [Lean main].
  - C = E holds at any apart placement, under the explicit premise `hMGU` [Lean main].
  - For another regime over compatible objects, its five composition entries can be checked against fusion (§12.2). That use has not been tried [hypothesis].
- **The data points:** the sign test, RST's orientations and exact bases, IG's single-cycle pole, and Girard's weight and instantiation.

### 12.7 Closing the phase

- The phase closes when all six exit conditions hold.
- There are then no further multiplicative obligations. Additives and exponentials are not started.
- The next phase's plan was reviewed and approved (reviews 17 and 18). It starts when this phase closes: at most two agents, by hand and scripts, and no formalisation or promotion during its first milestone.
- One mechanical consolidation follows the promotion: the declarations that Theorem W's modules copy from the model, such as the dual witness family and the gluing lemmas, are consolidated. It does not delay closing.

---

## 13. Limitations and open checks

### 13.1 Scope

- **The logic is MLL without units.** Additives, exponentials and units are outside the phase.
- **The model is an experimental reconstruction.** It is not ES2022 as printed, and no equivalence with ES2022's semantics is claimed (§1.3).
- **The domain is restricted.** The results hold at apart placements, mostly on nonempty sequents, and for ray-injective execution only.
- **"Static" is not "constructive"** (§1.5).
- **H3 and H4 have no necessity evidence**, and the necessity of H2's relocation basis is not shown (§5).

### 13.2 What is not in Lean

- **The identity of §9** in its general form: only its tree case and the member form are in Lean [hand].
- **The necessity witnesses of Theorem E** [hand].
- **The RST and IG results** [derived; computed].
- **The Girard check** [hand; computed].
- **That the localised model cannot instantiate atoms** [hand, consistent with H3 and H4; no Lean statement].
- **The converse of the partition-tree bridge.** It is not formalised, and it became unnecessary for static correctness.
- **The bridge from the model's graded cut law to `polar_free_pair`** [hand].

### 13.3 Results that stay research records

- **Theorem E in the abstract** (`ProbeEmergence`) is on the research branch. The model's degree-0 forms are on `main`, in the experimental library. It is a candidate for later promotion to the public library, and not a condition of closing the phase. If it is promoted, the general conservation identity must stay distinct from the conditions that force binary cells: the count from a tree and `|Q| = n − k⊗` (`ProbeEmergence.count_of_tree`), on one side, and (S1) with (Z) (`ProbeEmergence.binary_emergence`), on the other.
- **The grade characterisation** (`inhabited_iff`, `inD_iff_generated`) stays a research record. It was read but not elaborated for this report.
- **Star deletion** (`ProbeResidual.starDeletion_not_closed_context`) stays a research record.
- **Reconstruction** (`compD`, `derivIso`, `derivHomIso` and the results about them) stays a research record. The agreement theorems do not need it (§2.4).

### 13.4 Checks made after the agreement layer

- **The independence of S and C from `hMGU`** was measured again on the tree that has `CompositionExecution` and `CompositionAgreement` [computed].
  - The closures of the static roots contain no constant whose type mentions `SingleEquationMGUExists`, and no constant of the two modules.
  - `hMGU` is confined to the 52 declarations of those modules that take it, in each as the first explicit argument.
- **The hypothesis forms of the agreement theorems** are as §2.4 states: `hMGU` first, and the closure parameters `hC` and `hA` in place of Theorem W.

### 13.5 Sources not checked

- Phase semantics, Fleury–Retoré, and cyclic and planar proof nets: not consulted for this report.
- Ludics' incarnation stays an [analogy].
- Maieli 2019 is used through Acclavio–Maieli, and was not read.
- Danos and Regnier's 1989 paper was not accessible.

### 13.6 Open points of the Girard check

- The reading for links of arity other than 2 is a hypothesis (§11.5).
- Whether TS I counts a closed diagram, the empty star, as the empty constellation bears on how TS I's mechanism treats `(X)`. The partition reading does not depend on it.
- The explanation of the difference between Girard's mechanism and RST's is a hypothesis (§11.7).

---

## Appendix A. Provenance

The research is tracked on issue #58 (C3) of `synthetic-research/transcendental-syntax`. This appendix gives the chronology that the main text leaves out.

### A.1 Trees and branches

| Tree | Role |
|---|---|
| `main` at e6fc81a (tree 4dec83e), after #441 | Every [Lean main] label. The 255 constants of the earlier layers were elaborated at 4cf96d9 (tree 1e4aa22), and the 23 of the agreement layer on tree 4dec83e. #441 changed no existing constant's type: 0 changed hashes (Appendix B). |
| `research/c3-v0-multiplicative` at a415129 | Every [Lean research] label: Theorem E, star deletion and the reconstruction records. It is also the source of the probes that packages 6 to 8 promoted: static correctness, cut elimination, static composition and the three-way correspondence. |
| `research/c3-v0-profiles` at ca2259f | The grade characterisation, read only |
| `research/c3-cell-identity` at 9e170ce | The research form of proof identity, read only |

### A.2 Result-by-result provenance

| Result | Main modules | Merged in | #58 records |
|---|---|---|---|
| Main-library foundations used here | `LocatedSoundness` (`PlacedApart`), `LocatedCutElimination` (`ComposesThrough`, `PairReduces`), `LocatedOneClassOrientation` (`placedSign`), `DerivationPartitions` | #321, #347, #353, #364 | — |
| `hMGU`'s statement, and the bridge | `FinitePrincipalMGUExistence`, `BinaryUnifierCorrespondence` | #53; the bridge module named in #88 | — |
| Earlier layers of the localised model used here | `Atoms` (#371), `SourceUniverse` (#373), `Associativity` (#374), `Cut` (#376), `BalancedCompleteness` (#382), `SequentStarPartitions` (#383), `SelectionIndependence` (#384), `PlacementTrees` (#385), `WiredCut` (#387), `AddressIndependence` (#388), `AddressDependence`, `ContractionCounterexamples`, `EmptySequent`, `IdentityFailures` (#389), `CanonicalIdentity` (#390), `UnitLaws`, `IdentityCriterion` (#391), `TensorRule` (#393), `CutDerivationExamples` (#397), `CorrectLinkings`, `DefinableArrows`, `CutDerivationImage` (#398) | #371–#398 | — |
| Erasure of plain rays, padded vehicle | `PlainRayErasure`, `ErasureCongruence`, `PaddedVehicle` | #401 (2ae0d05) | 7145720959 |
| Conflict preservation | `ConflictPreservation` | #402 (ceead84) | 7159624681 |
| Tree count | `PartitionTreeCount` | #403 (853fa9e) | 7169683749 |
| Member count, variable pairing, fused star | `MemberCount`, `VariablePairing`, `FusedWires` | #404 (2d12dd2) | 7139032976, 7144402138 |
| Sign test, definability as a behaviour, admissibility tests | `SignTest`, `DefinabilityBehaviour`, `AdmissibilityTests`, `ColourTests` | #406 (97e226d) | 7156145050, 7148022571 |
| The sign-tested sector, graded cut law, defect | `DefectGrading`, `SignTestedCut`, `VariableMembers`, `GradedStarPolycategory` | #408 (4813cd6) | 7157640907, 7158807071, 7160643119 |
| Degree 0 up to `~E`; agreement of composed linkings | `ErasedArrowClasses` | #410 (d616bfe) | 7160643119 |
| The normalisation kernel and its structural form | `NormalisationKernel`, `StructuralNormalisation` | #411 (4bd0af3), #412 (34a32f9) | — |
| Raw cut = wired cut | `RawCut` | #415 (9661e4c) | 7145763312 |
| Package 5: Local Yeo, the bridge, cell nets, (de)sequentialisation | `LocallyColouredGraphs` and its walks, `LocalYeoPrinciple`, `LocalYeo`, `PartitionTreeGraph`, `CellNets`, `CellNetDesequentialisation`, `CellSequentialisation` and its supporting modules | #413, #414 (da67322), #416 (95326e3), #417 (9e984b7), #418 (b989f75) | 7170659053 (plan), 7174148250 (record) |
| Theorem W, gluing | `CellNetPartitions`, `CellNetWitnesses`, `PartitionGluing` | #419 (5e1dd7b) | 7175241881 |
| Proof identity (Theorem X, Fact C, Theorem K) | `CoxeterWords`, `CoxeterPresentation`, `CellDerivationMoves`, `ODerivations`, `CellDerivationExchange`, `CellNetSides`, `CellDerivationCommutation`, `CellProofIdentity` | #420–#425 (321b200) | 7172608618, 7175568656 (plan), 7186564100 (record) |
| G, provability, axiom fusion | `GeneralisedAxioms`, `GeneralisedAxiomProvability` | #426 (7595f17) | 7160169605, 7161002226 |
| G-nets, A1, fused blocks | `GNets`, `GNetStarPolycategory`, `BlockFusion`, `GNetFusion` | #427 (4d663a5) | 7163095869, 7163480839, 7164175570 |
| The net of a derivation, the interpretation as the net | `AxiomStars`, `DerivationNets` | #428 (ee2a164) | 7166784177 |
| G-shaped constellations, sequentialisation of G-nets, Lemma Sw | `GNetCells`, `GSequentialisation`, `SwitchingWitnesses`, `SwitchingPartitionWitnesses`, and others | #429 (0bf35d8) | 7170320520, 7166971009 |
| A2's kernel | `GProofIdentity` | #430 (97c7d48) | 7173167513 |
| Static correctness | `GNetConditions`, `GStaticCorrectness` | #431 (2e620aa), renamed by #432 (0444c4d) | 7175241881 |
| G's syntax, moved | `GeneralisedAxiomSyntax` | #433 (161d3c2) | — |
| The static net and the cut namings, moved | `GDerivationBlocks`, `CutNamings` | #434 (aa45e1b) | — |
| Cut reductions, weak normalisation | `GExchangeWords`, `GCutReductions`, `GCutElimination` | #435 (89b86d2) | 7177034257, 7178619481 |
| Block fusion and its laws | `StaticFusion`, `StaticFusionLaws` | #436 (0ba3c0f) | 7178619481 |
| The static net with cuts, S = C | `GStaticNetsWithCuts` | #437 (1bd8dc3) | 7178619481 |
| Static composition of G-nets | `GNetStaticComposition` | #438 (fb3db57) | 7179801923 |
| Its laws | `GNetCompositionLaws` | #439 (d8bd8ab) | 7179801923 |
| Composition on derivations, `composition_static` | `GDerivationComposition` | #440 (4cf96d9) | 7179801923 |
| C = E, S = E, the interpretation preserved | `CompositionExecution`, `CompositionAgreement` | #441 (e6fc81a) | 7179801923, 7188439704 |
| Theorem E (abstract) | research only | — | 7155975762, 7156145050, 7163673518, 7166784177 |
| RST: Theorem Z, conservation, Prop Z′ | — | #405 documents Theorem Z | 7158574242, 7159268252, 7159624681 |
| IG: σ*, the genus count | — | — | 7163455686 |
| The charge and the grades | profiles branch | — | 7161106592, 7163620044 |
| The identity of §9 | — | — | 7166784177 |
| Partition orthogonality, `W(C)` and `O_C` | — | — | 7085933986, 7086100959, 7086228062 |
| N against j; residual policies; whether degree 0 is selectable (open) | — | — | 7157319501; 7146431491; 7156512836 |

The "Merged in" column gives the PR that introduced the module, or the PR in which the cited declaration arrived. Every [Lean main] statement was re-elaborated for this report (Appendix B).

### A.3 The promotion packages

- **Package 5** (#413, #414, #416, #417, #418): layers 1 and 2 of the generalised sequentialisation, in the scope that review 9 approved. Record: 7174148250. Theorem W (#419) followed it separately.
- **Package 6** (#420–#425), complete with #425 as 321b200, tree 33c6154: generic proof identity, +380 declaration hashes. Record: 7186564100.
- **Package 7** (#426–#432), complete with `main` at 0444c4d, tree ce0d1fb: G, G-nets, A1, the net of a derivation, G's sequentialisation, A2's kernel, static correctness, and the tree-condition names; +916 hashes. 7F, reconstruction, was folded into package 8 (review 14). Record: 7189493660.
- **Package 8**, static composition as the primary composition. Plan: 7188439704.
  - 8A (#433) and 8A′ (#434) only moved declarations.
  - 8B (#435): S. 8C (#436): fusion and its laws. 8D (#437): the static net with cuts and S = C. 8E (#438): closure and `NetP`. 8F (#439): its laws. 8G (#440): `DerivE`, `derivCompE`, `derivIsoS` and `composition_static`.
  - 8H (#441): the agreement with execution. It adds `CompositionExecution` (119 declarations) and `CompositionAgreement` (30), with `StarIsoUnits.trans`. 52 declarations take `hMGU`, each as its first explicit argument: the 46 essential research ones, `fuseBlocks_presents_comp`, and the 5 new or restated statements [computed].
  - Package 8 is complete with #441: `main` at e6fc81a, tree 4dec83e.
  - Approved renames: `compDS` → `derivCompE`, `compP` → `netCompP`, `sblocks`/`snet` → `staticBlocks`/`staticNet`, `derivArrowsS_rightStarUnits` → `derivArrows_rightStarUnits`, `WireLink` → `BlockWireLink`, `compRep` → `repComp` and `compP_eq_compN`, `actP_eq_actN`, `identP_eq_identN` → `netCompP_eq_netCompE`, `netActP_eq_netActE`, `netIdentP_eq_netIdentE`. On #441, `cutUnion_siteVarRays` became `CompositionExecution.cutUnion_blockNet_siteVariableRays`, to avoid a visible clash, and the duplicate `GNet.noPlain'` was not ported. `derivIsoS` and `netIsoPE` keep their names. `compD` is not promoted.
- **Exit condition 5** is packages 6–8 (review 15).

### A.4 Verification of the merged PRs

- Each PR of packages 6 to 8 was checked twice on its exact landing tree, by its author and independently by the coordinator.
  - After each merge, `main`'s tree was confirmed to equal the verified tree.
  - Fidelity to research was checked by a four-category comparison of every constant and by a type-hash tool.
- GitHub Actions ran nothing from 2026-11-22 because of a billing block. The local CI was the gate.

### A.5 Audits behind this report

- **The inventory**, 2026-11-26. It printed 292 constants with `#check` and `#print axioms`: 149 on `main` at 4d663a5 and ee2a164, and 143 on research a415129, all with the standard axioms. It also reproduced the coordinator's constant closures on research, and checked TS IV, TS I and Eng against the sources.
- **The draft check.** It re-elaborated the inventory's 149 main constants, and 54 more, on `main` at 2e620aa: 203 constants with the standard axioms.
- **The final check**, for this text. 255 constants on `main` at 4cf96d9 (tree 1e4aa22), 22 of them with no axiom. Constant closures were re-measured on the same tree (§2.6), and the instance of `hMGU` at `MLL.signature` was re-elaborated.
- **The agreement-layer check.** The 23 names of `CompositionExecution`, `CompositionAgreement` and `StarIsoUnits.trans` that this report cites were elaborated with `#print axioms` on tree 4dec83e. They use the three standard axioms, and `StarIsoUnits.trans` uses none. The closures of §2.4 to §2.6 for these modules were measured on the same tree.
- **The degree-0 composition check.** The closure of `IsComposedLinking` was measured on `main` at 89b86d2, and again on 1e4aa22: 223 constants both times.
- **The Girard check script** (`eta_check.py`) ran exhaustively up to 6 leaves. The coordinator checked the six-step proof by hand and reran the script up to 4 leaves.

### A.6 Incidents

- **#421** merged four seconds before its author pushed a merge of `main` into the branch. The push re-created the deleted branch. It was deleted again, and from then on the porter checked each PR's state before every push.
- **#431** merged before the rename commit existed. The author was stopped before pushing to the merged branch, and the rename came as #432.
- **A verification gap.** The coordinator's verification of package 7 compared types through the author's own name map, and it missed decision 4(d), the tree-condition names. The review caught it, and the checks now compare names against the plan's decisions.
- **A worktree** that the inventory agent was still using was removed. One command failed at its `cd`, and nothing ran.
- **CI.** The billing block meant that no Actions job ran from 2026-11-22 (A.4).

### A.7 Decisions that shaped the report

- **Review 9** approved package 5's scope.
- **Review 11** approved the exit gate (7174665884): six conditions, and the multiplicative fragment not extended until the next direction is reviewed.
- **Review 12** approved package 6, and fixed the framing that the switchings suffice among the three families compared, not globally.
- **Review 13** approved package 7, and asked for a reassessment of reconstruction once static composition existed.
- **Review 14** (7187117906) folded 7F into package 8. It set the objective of three independently specified constructions connected by theorems. It also fixed the principle that definitions must be independent, and no correctness argument circular, but not every supporting proof independent.
- **Review 15** approved package 8 (7188439704), fixed exit condition 5 as packages 6–8, and chose D1 for the next phase.
- **Review 16** (7190217409) decided the following:
  - the fourth category for composition, with its four parts;
  - D2's first step in parallel, by hand only;
  - the mechanism-specific switch rules;
  - D1's polymorphic axis and composition column;
  - Theorem E as a candidate for later promotion;
  - a self-contained report, with provenance in appendices;
  - one mechanical consolidation PR;
  - closing when the six conditions hold.
- **Review 17** (7194262616) approved the next phase with amendments: seven conditions, five composition entries, the order of the milestones, the evidence statuses and the switch rules.
- **Review 18** (7194465397) approved the amended plan, with three qualifications:
  - refutation relative to a stated class of realisations;
  - independently defined tests, and three levels of result;
  - comparable weight for D1 and D2.
- **The review of #441** approved the agreement layer. It asked this report to describe the layer as a conditional compositional correspondence in the localised stellar model:
  - the syntactic composition, static fusion and execution kept apart;
  - the MGU premise not called discharged;
  - the model's composition not called one for arbitrary regimes.

### A.8 Corrections recorded on #58, and changes from the analysis note

- **The Theorem E posts** (7155975762, 7156145050, 7163673518) carry "Corrected" blocks since 2026-11-26. They cite TS I §4.1, TS IV §3.4's objective and subjective weighing, A.1's "not necessary", and the Girard check. 7155975762's sentence "no paper … uses the count" is qualified.
- **The analysis note of 2026-11-25** (`lit/next-directions.md`) was the analytic basis of the draft. This report supersedes it where they differ.
  - Static composition now exists.
  - The static correspondence needs no `hMGU`.
  - The inference that "Girard's weight, not instantiation, is what rules fused pairs out" is withdrawn for variables (§11.6).
  - Its single Conjecture P trigger is replaced (§12.4).
  - TS I's η-expansion passage is on p. 10, not p. 11. TS IV replaces the units in §3.4, not §2.4. Girard's weight `2 − k` is TS IV's "oversimplified" objective case.
  - "Three-way" now names exit condition 4. The emerges/selected/presupposed split is the classification of §8.
- **The package 8 plan's hypothesis** that `normalForm_equiv`'s dependence on correctness would disappear once the kernel was rebuilt on package 6 was refuted during 7E. The dependence goes through Theorem K.
- **The package 6 record's** "the apartness hypotheses are necessary" holds for two internal lemmas only (§6.2).
- **Renumbering against the analysis note.**
  - Emergence: E1–E9 are unchanged. The old E10, proof identity, moved to P9. The old E11 is E10, and the old E12 is E11.
  - Selection: S1–S7 are O1–O7.
  - The old E4's composition is EC2, and the old E6's composite of G-proofs is EC1.

---

## Appendix B. Evidence labels, and how each kind was checked

| Label | What it means | How it was checked |
|---|---|---|
| **[Lean main]** | A declaration of the main or experimental library on `main` | Each name was resolved by suffix over the environment of `TranscendentalSyntax`, `Experiments`, `Calibration` and the bridge module. Then `#check` and `#print axioms` were run on it, through `lake env lean` on a scratch file, in a worktree at `main`'s tree 1e4aa22, with no build. All 255 constants use at most `propext`, `Classical.choice` and `Quot.sound`. The 23 names of the agreement layer were elaborated the same way on tree 4dec83e. Statements were read from the printed types, and hypotheses from the binders. |
| **[Lean research]** | A declaration on research a415129 | The same procedure on research, by the inventory: 143 constants, all with the standard axioms. |
| **[Lean research, unelaborated]** | A declaration on `research/c3-v0-profiles` | Read with `git show` at ca2259f, not elaborated |
| **[computed]**, closures | A constant-closure measurement | The transitive closure of the constants used by a declaration's type and value, and by the constructors of inductives, as `Lean.CollectAxioms` traverses them. The closure's names were then searched for markers. Hits were inspected by name, so names like `CellNets.CDeriv.*` are not counted as nets. A name marker can miss a constant whose name does not reveal its role. Type mentions of `SingleEquationMGUExists` were checked constant by constant. |
| **[computed]**, scripts | The output of a script | The Girard check's `eta_check.py` and the inventory's `instantiation_check.py`, run with `python3 -I`; the atomic-closure searches; the enumeration of partitions up to 7 leaves; the RST orientation enumeration; the IG computation. The scripts are in the research scratch areas named in Appendix A. |
| **[hand]** | A written argument | Checked by a second reader: the coordinator, or the inventory where marked. The identity of §9, the necessity witnesses of Theorem E, the six-step proof of §11.3 and the symmetry argument of §11.4 were re-checked for this report. |
| **[derived]** | A reader's proof in another paper's setting | Checked on #58 by the coordinator |
| **[reading]** | From a source | Quoted or paraphrased from the source, with its page. TS IV is the author PDF of 24 January 2022. TS I and Eng's thesis (version 2) were read from their texts. The inventory checked these quotations against the rendered pages. |
| **[hypothesis]**, **[analogy]** | Not established | Kept apart from exhibited mechanism, and never upgraded by the strength of other evidence |

**What the closures do and do not show.**
- They show which constants a definition or theorem depends on, transitively.
- Nineteen static roots were measured: the three static compositions, actions and identities, `fusionLaws`, weak normalisation, `GDeriv.normalForm_equiv`, `composition_static`, `steps_cutForm_net`, `GDeriv.Steps.staticBlocks`, the two closure theorems, the two sets of laws, `derivIsoS`, the static correspondence and `IsComposedLinking`.
  - None of them has in its closure a constant named for the wired cut, the interpretation, the executed composite (`repComp`, `homComp`), frozen contraction or MGU.
  - None has a constant whose type mentions `SingleEquationMGUExists`.
- Seven private graph lemmas about raw constellations reach the closures of the closure theorems, `derivIsoS` and the static correspondence. They live in the main library's execution modules (`PartialExecutionTreeComponents`, `ExecutionLinkPaths`, `PartialExecutionNormalisation`), and they execute nothing.
- Closure sizes depend on the tree. The figures in §2.6 are for 1e4aa22, and the research figures for a415129 differ slightly.

**Hygiene.** The scratch Lean files contain no `sorry`, `decide`, `native_decide` or axiom. Every repository and worktree was used read-only.
