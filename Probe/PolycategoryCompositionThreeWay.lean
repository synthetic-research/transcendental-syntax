import Probe.PolycategoryStaticFusion
import Probe.PolycategoryStaticNetCuts
import Probe.PolycategoryFusionClosure
import Probe.PolycategoryFusionExecution

/-!
# Probe (research only, #58 C3): composition three ways for G, and their correspondence (P6)

Package P6 of the static-composition design (`lit/static-composition-design.md` §§6.3, 7), the
last package of static composition for the calculus G. Every result is [Lean]. This header is the
summary of static composition, packages P0–P6.

**Static composition is the primary construction.** Composition of G-proofs is defined statically,
twice: by cut elimination on derivations (S) and by fusion of blocks on G-nets (C). The executed
composite (E) is their interpretation in the stellar model, and the agreement of the three is a
theorem. Nothing static is defined through execution.

**Three independent definitions.** None is defined from another.
- **(S) Syntactic cut elimination** (P0, P2). Thirteen rules at the root of a positional cut
  (`GDeriv.CutRed`), in any context (`GDeriv.Step`), and their sequences (`GDeriv.Steps`). The axiom
  rule merges two generalised axioms (`cutMerge`, closed in G by `gAxiom_cutMerge_of_dual`). Weak
  normalisation by a topmost-cut strategy (`GDeriv.exists_cutFree_steps`). On the classes of
  cut-free derivations, `compDS` is the class of a cut-free reduct of the cut-form of
  representatives.
- **(C) Static fusion** (P1, P3, P4). A specification on blocks, addresses, wires and variable
  classes (`IsFusion`): one block per component, the entries off the wire ends, the variables
  merged exactly along the wires. No MGU: variable-to-variable equations are solved by their
  quotient. `fuseBlocks` chooses a fusion and `fuseCut` fuses along a cut's wires, placed as
  `compRep` places its operands. The static net of a derivation with cuts fuses at each cut
  (`GDeriv.sblocks`). On G-nets: `GNet.fuse`, and `compP` on `NetP` (G-nets up to presentation),
  with relocation `actP` and the identities `identP`.
- **(E) Execution** (the existing stellar model). The wired cut after naming (`compRep`), its G-net
  (`GNet.comp`), `compN` on `NetE` (G-nets up to `~E`), the interpretation of derivations
  (`GDeriv.interp`, whose cut clause is Shulman's `homComp`), and `compD`, the class of a cut-free
  reconstruction through the interpretation.

**What each leg needs.**
- S needs nothing: no `hMGU`, no correctness, no Theorem W.
- C needs nothing for its definition and its laws: `fusionLaws : FusionLaws` (P1) has no
  hypothesis. Its closure, the fusion of correct G-nets is a correct G-net, goes through route R-a
  with Theorem W: sequentialisation, weak normalisation, S = C, then B1 and B4 (`fuseClosed`, here
  `fuseClosedW hW`). The definitions `GNet.fuse` and `compP` take closure as an argument
  (`FuseClosed`), so their constant closures contain no cut reduction.
- E needs `hMGU`.

**Where `hMGU` enters**: only where something executes, in `compRep`, `GNet.comp`,
`GDeriv.interp`, `compN` and `compD`, and in the theorems that mention them: C = E (P5, and its
discharged forms here), `GDeriv.exists_cutFree_interp`, `GDeriv.interp_eq_snet`, the preservation
of the interpretation, `composition_execution`, and on the quotients `compP_eq_compN`,
`actP_eq_actN`, `netPToE_derivToNetS`, `netIsoPE` and `compDS_eq_compD`.

**The correspondences.**
- **S = C** (P3, static). Each rule keeps the static net up to presentation
  (`GDeriv.Step.sblocks'`), and the static net of a cut-free derivation is its net, literally
  (`GDeriv.sblocks_eq_blocks`). So the net of a cut-free reduct of the cut-form presents the static
  fusion of the operands' nets (`steps_cutForm_net'`), and two cut-free reducts of one derivation
  are `GDeriv.Equiv` (`GDeriv.normalForm_equiv'`). No confluence is used.
- **C = E** (P5, with `hMGU`). The static fusion of the blocks of two G-nets presents their wired
  cut, at any apart placement (`FusionExecution.fuseBlocks_presents_wiredCut'`); at the roots
  `fuseCut_plainSite_compRep'`, and for cut-free derivations `fuseCut_blocks_plainSite_compRep'`.
- **S = E** follows from the two (`composition_execution`).

**Derivations with cuts** (§6.3).
- `GDeriv.exists_cutFree_interp`: every derivation has a cut-free derivation with the same
  interpretation and a presentation-equivalent static net. By induction. The `⅋`, `⊗` and exchange
  clauses of the interpretation and of the static net are compositional, so these cases need no
  stellar lemma. At a cut, the cut-free derivations of the premises are cut and reduced (weak
  normalisation); the reduct's net presents the static fusion (`Steps.sblocks`); and the
  interpretation of the cut is the class of the executed composite (`homComp_cls`), which the static
  fusion presents (C = E for cut-free derivations).
- `GDeriv.interp_eq_snet`: the interpretation of a derivation with cuts is the class of its static
  net, as `GDeriv.interp_eq_net` is for cut-free derivations; sign-testedness moves along `~ps` by
  `(signTestedOver_closed hMGU).congr`.
- `GDeriv.CutRed.interp`, `GDeriv.Step.interp` and `GDeriv.Steps.interp`: reduction keeps the
  interpretation, from the preservation of the static net and `cls_eq`
  (`GDeriv.interp_eq_of_sblocks`). No stellar law is proved per rule.

**The two theorems** (§7.1).
- `composition_static`, static. For cut-free operands, the cut-form has a cut-free reduct; any two
  are `GDeriv.Equiv`; and the net of each presents the static fusion (S = C).
- `composition_execution`, with `hMGU`. The static fusion is `~ps` the executed composite (C = E),
  and `compD` of the classes is the class of every cut-free reduct of the cut-form (S = E).

**On the quotients** (§7.2).
- `NetP` is `NetE`, statically (`netPToE`, `netEToP`): on G-nets, presentation equivalence of the
  stars is `~E` (`GNet.presentationEquivalent_iff_sameErased`), since `~E` is `~ps`
  (`GNet.sameErased_iff`) and `~ps` forgets only the sites of plain rays
  (`forgetSite_of_not_plain`), of which a G-net has none.
- Through it, static composition is the executed one (`compP_eq_compN`, C = E), and so are the
  action (`actP_eq_actN`), the identities (`identP_eq_identN`, static) and the bijection with the
  derivations (`netPToE_derivToNetS`). So the identity on G-nets is an isomorphism of
  `∗`-polycategories with units from `NetP` onto `NetE` (`netIsoPE`).
- Composition by cut elimination is the composition by reconstruction (`compDS_eq_compD`, S = E).

So composition on derivations and on G-nets is the static one, and the executed composition is a
theorem about it.

**Outside sources of C = E.** P5's proof uses no cut reduction, no static net with cuts and no
static correctness of G-nets. Two sources in the area of correctness enter:
- **GShape's decoding of cells**: `GNet.cells` is defined through `GNet.toGShape`, and the cells'
  net is a G-net by `GNet.ofPresentationEquivalent`; these are structural definitions;
- **the main library's MLL+MIX sequentialisation, through the interpretation**: the derivation form
  uses the operands' G-nets `leftGNet` and `rightGNet`, which are correct by A2's interpretation
  clause (`GDeriv.interp_eq_net`); it reaches `Sequentialisable` and `sequentialisable_of_acyclic`
  through the definable tensor arrow.

**Correctness in the static legs.** Only `GDeriv.normalForm_equiv` reaches a correctness notion:
`CellNets.Correct`, through the G kernel (A2's static kernel
`GDeriv.net_presentationEquivalent_iff`, whose proof goes through the desequentialisation of
cells). No static definition takes a correctness hypothesis; closure (route R-a) takes Theorem W.

**The discharged forms.** P3's and P5's theorems take the laws of fusion as an argument `hF`; P4's
take `hF`, P3's two theorems (`hSC`, `hNF`) and the two closures (`hC`, `hA`). Here each is
discharged: `hF := fusionLaws`, `hSC := @steps_cutForm_net`, `hNF := @GDeriv.normalForm_equiv`,
`hC := fuseClosedW hW` and `hA := actClosedW hW`. A prime marks a form with no hypothesis left
(but `hMGU` where something executes); a final `W` marks one whose only hypothesis is Theorem W.
- P3: `axAx_sblocks'`, `GDeriv.CutRed.sblocks'`, `GDeriv.Step.sblocks'`, `GDeriv.Steps.sblocks'`,
  `GDeriv.normalForm_equiv'`, `steps_cutForm_net'`.
- P5: `FusionExecution.fuseBlocks_atomic'`,
  `FusionExecution.fuseBlocks_presents_frozenContraction'`,
  `FusionExecution.fuseBlocks_presents_wiredCut'`, `FusionExecution.fuseBlocks_presents_comp'`,
  `fuseCut_blocks_presents_compRep'`, `fuseCut_blocks_plainSite_compRep'`, `fuseCut_presents_comp'`,
  `fuseCut_presents_compRep'`, `fuseCut_plainSite_compRep'`, `fuseCut_ax_plainSite_compRep'`,
  `fuseCut_single_blocks_plainSite'`, `compRep_ax_plainSite_blockMerge'`.
- P4, with no hypothesis left: `FusionClosure.normalClass_eq'`, `cutForm_reducts_equiv'`,
  `compDS_mk'`, `normalForm_equiv_cutForm'`.
- P4, with Theorem W: `fuseClosedW`, `actClosedW`, `GNet.fuseBlocks_gnetW`, `GNet.actBlocks_gnetW`,
  `GNet.fuseW`, `GNet.actW`, `compPW`, `actPW`, `derivToNetS_compDSW`, `derivToNetS_actDW`,
  `derivIsoSW`, and the two structures `netP_rightStarUnitsW` (`NetP` with `compPW`) and
  `derivArrowsS_rightStarUnitsW` (`DerivE` with `compDS`).
- **The definitions are wrappers.** The parametrised definitions of P4 (`compP`, `actP`,
  `GNet.fuse`, `GNet.act`, `derivIsoS`) stay the primary ones, and the `W` forms are wrappers,
  because discharging pulls route R-a's proof constants (cut reduction and sequentialisation) into
  their constant closures. The numbers count names in each constant closure [computed]:
  - `compP` has 2922 constants, none of cut reduction or sequentialisation; `compPW` has 8124,
    with 17 names of `GDeriv.CutRed`, 12 of `GDeriv.Steps`, 20 of `GDeriv.Step`, 225 of `sblocks`,
    7 of (de)sequentialisation, and `CellNets.Correct`. `GNet.fuse` (2208) and `GNet.fuseW` (8113)
    differ by the same names.
  - `actP` (2897) and `actPW` (6638), `GNet.act` (2182) and `GNet.actW` (6627): the `W` forms add
    the 7 names of sequentialisation and `CellNets.Correct`, and no cut reduction.
  - `derivIsoS` (7419) already has cut reduction through `compDS` (14 names of `GDeriv.CutRed`);
    `derivIsoSW` (9016) adds `sblocks` (225 names) and the proofs of the laws of fusion.
  - The 7 names containing `Execution` in each `W` form are private graph lemmas of the main
    library's sequentialisation (in `ExecutionLinkPaths`, `PartialExecutionNormalisation` and
    `PartialExecutionTreeComponents`); no MGU, wired cut or sign test is among them.

**Independence**, checked on the constant closures [computed].
- `composition_static` (6750 constants) has no name of execution, of an MGU, of `compRep`, `compN`
  or `compD`, of an interpretation or of the sign test. It has cut reduction, the static net and
  fusion, and `CellNets.Correct` with 6 names of desequentialisation, through the G kernel.
- `compP` has no cut reduction, and `compDS` (2467 constants) no fusion and no execution.
- The identification of `NetP` with `NetE` (`netPToE`, 1855 constants) has no name of execution,
  of an MGU, of the wired cut or of the sign test.

**Hypotheses**: `hW : CellNets.WitnessOrthogonal`, Theorem W (proved in `main`, #419; the promotion
discharges it), and `hMGU` where something executes. Nothing else.

Scope: G-nets and cut-free G-derivations at root placements; the calculus G with cut, unchanged.
Equality kinds: presentation equivalence (of constellations, and `BlocksPresEquiv` of block lists),
`~ps` and `~E` (`PlainSiteEquivalent`, `SameErased`), `GDeriv.Equiv`, and equality in the
quotients (`DerivE`, `NetP`, `NetE`) and in Shulman's hom-sets.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeGNetStar (NetE gnetSetoid compN actN identN)

/-! ## The discharged forms: P3 -/

section DischargeStaticNet

/-- **S = C at the axioms** (P3's `axAx_sblocks`, the laws discharged). -/
theorem axAx_sblocks' {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) {k l : Nat}
    (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
    BlocksPresEquiv (GDeriv.ax (cutMerge e₁ k e₂ l) (gAxiom_cutMerge_of_dual h₁ h₂ hk hl hd)).blocks
      (fuseCut (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (GDeriv.ax e₂ h₂).blocks (GDeriv.ax e₁ h₁).blocks) :=
  axAx_sblocks fusionLaws h₁ h₂ hk hl hd

/-- **Each of the thirteen rules keeps the static net** (P3's `GDeriv.CutRed.sblocks`, the laws
discharged). -/
theorem GDeriv.CutRed.sblocks' {L : List Formula} {D D' : GDeriv L} (h : GDeriv.CutRed D D') :
    BlocksPresEquiv D.sblocks D'.sblocks :=
  h.sblocks fusionLaws

/-- **One step keeps the static net, in any context** (P3's `GDeriv.Step.sblocks`, the laws
discharged). -/
theorem GDeriv.Step.sblocks' {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') :
    BlocksPresEquiv D.sblocks D'.sblocks :=
  h.sblocks fusionLaws

/-- **Reduction sequences keep the static net** (P3's `GDeriv.Steps.sblocks`, the laws
discharged). -/
theorem GDeriv.Steps.sblocks' {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    BlocksPresEquiv D.sblocks D'.sblocks :=
  h.sblocks fusionLaws

/-- **Two cut-free reducts of one derivation are equivalent** (design §4.5; P3's
`GDeriv.normalForm_equiv`, the laws discharged). -/
theorem GDeriv.normalForm_equiv' {Γ : List Formula} {D d d' : GDeriv Γ} (hd : d.CutFree)
    (hd' : d'.CutFree) (h : GDeriv.Steps D d) (h' : GDeriv.Steps D d') :
    GDeriv.Equiv d d' hd hd' :=
  GDeriv.normalForm_equiv fusionLaws hd hd' h h'

/-- **S = C** (design §4.6; P3's `steps_cutForm_net`, the laws discharged): the net of a cut-free
reduct of the cut-form presents the static fusion of the operands' nets. -/
theorem steps_cutForm_net' {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d) :
    d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)) :=
  steps_cutForm_net fusionLaws d₂ h₂ d₁ h₁ hd h

end DischargeStaticNet

/-! ## The discharged forms: P5 (C = E), with `hMGU` -/

section DischargeExecution

/-- **Two one-block G-nets cut along a literal fuse into one block** (P5's
`FusionExecution.fuseBlocks_atomic`, the laws discharged). Static: no `hMGU` and no wired cut. -/
theorem FusionExecution.fuseBlocks_atomic' {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {b₁ b₂ : Block}
    (e₁ : N₁.stars = blockNet [b₁]) (e₂ : N₂.stars = blockNet [b₂]) (hA : A.leafRoutes = [[]]) :
    BlocksPresEquiv (fuseBlocks (cutWires A w v) ([b₁] ++ [b₂])) [blockMerge w v b₁ b₂] :=
  FusionExecution.fuseBlocks_atomic hap e₁ e₂ fusionLaws hA

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The core of C = E, at the frozen contraction** (P5's
`FusionExecution.fuseBlocks_presents_frozenContraction`, the laws discharged). -/
theorem FusionExecution.fuseBlocks_presents_frozenContraction' {A : Formula}
    {w v : SequentVertex} {Γ Δ : Placement} (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (FrozenCutCoherence.frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v (blockNet F) (blockNet G))) :=
  FusionExecution.fuseBlocks_presents_frozenContraction hMGU hap e₁ e₂ fusionLaws

/-- **The core of C = E** (P5's `FusionExecution.fuseBlocks_presents_wiredCut`, the laws
discharged): the static fusion of the blocks of two G-nets along the cut presents their wired cut,
at any apart placement. -/
theorem FusionExecution.fuseBlocks_presents_wiredCut' {A : Formula} {w v : SequentVertex}
    {Γ Δ : Placement} (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (ProbeFrozenCut.wiredCut hMGU A w v (blockNet F) (blockNet G)) :=
  FusionExecution.fuseBlocks_presents_wiredCut hMGU hap e₁ e₂ fusionLaws

/-- **The core, with `GNet.comp`** (P5's `FusionExecution.fuseBlocks_presents_comp`, the laws
discharged). -/
theorem FusionExecution.fuseBlocks_presents_comp' {A : Formula} {w v : SequentVertex}
    {Γ Δ : Placement} (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    {N₁ : GNet ((A, w) :: Γ)} {N₂ : GNet ((A.dual, v) :: Δ)} {F G : List Block}
    (e₁ : N₁.stars = blockNet F) (e₂ : N₂.stars = blockNet G) :
    (blockNet (fuseBlocks (cutWires A w v) (F ++ G))).PresentationEquivalent
      (GNet.comp hMGU hap N₁ N₂).stars :=
  FusionExecution.fuseBlocks_presents_comp hMGU hap e₁ e₂ fusionLaws

variable {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **C = E for cut-free derivations, up to presentation** (P5's
`fuseCut_blocks_presents_compRep`, the laws discharged). -/
theorem fuseCut_blocks_presents_compRep' (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)).PresentationEquivalent
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) :=
  fuseCut_blocks_presents_compRep hMGU fusionLaws d₂ h₂ d₁ h₁

/-- **C = E for cut-free derivations** (P5's `fuseCut_blocks_plainSite_compRep`, the laws
discharged). -/
theorem fuseCut_blocks_plainSite_compRep' (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    PlainSiteEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks))
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) :=
  fuseCut_blocks_plainSite_compRep hMGU fusionLaws d₂ h₂ d₁ h₁

/-- **The static composite presents `GNet.comp` of the operands' G-nets** (P5's
`fuseCut_presents_comp`, the laws discharged). -/
theorem fuseCut_presents_comp' (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)).PresentationEquivalent
      (GNet.comp hMGU (compRep_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftGNet hMGU Ψ₁ Ψ₂ d₁ h₁)
        (rightGNet hMGU Δ₁ Δ₂ d₂ h₂)).stars :=
  fuseCut_presents_comp hMGU fusionLaws d₂ h₂ d₁ h₁

/-- **C = E for G-nets at the roots, up to presentation** (P5's `fuseCut_presents_compRep`, the
laws discharged). -/
theorem fuseCut_presents_compRep' (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock)
      (N₁.cells.map toBlock))).PresentationEquivalent
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ N₂.stars N₁.stars) :=
  fuseCut_presents_compRep hMGU fusionLaws N₂ N₁

/-- **C = E for G-nets at the roots** (design §6.1; P5's `fuseCut_plainSite_compRep`, the laws
discharged). -/
theorem fuseCut_plainSite_compRep' (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    PlainSiteEquivalent
      (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)))
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ N₂.stars N₁.stars) :=
  fuseCut_plainSite_compRep hMGU fusionLaws N₂ N₁

/-- **C = E at two generalised axioms** (P5's `fuseCut_ax_plainSite_compRep`, the laws
discharged). -/
theorem fuseCut_ax_plainSite_compRep' {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂)
    {k l : Nat} (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = (GAxiom.sequent e₁)[k].dual) :
    PlainSiteEquivalent
      (blockNet (fuseCut (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (GDeriv.ax e₂ h₂).blocks (GDeriv.ax e₁ h₁).blocks))
      (compRep hMGU (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (gStar e₂) (gStar e₁)) :=
  fuseCut_ax_plainSite_compRep hMGU fusionLaws h₁ h₂ hk hl hd

/-- **Two one-block cut-free derivations, cut along a literal, execute to one star** (P5's
`fuseCut_single_blocks_plainSite`, the laws discharged). -/
theorem fuseCut_single_blocks_plainSite' (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {b₁ b₂ : Block}
    (hb₁ : d₁.blocks = [b₁]) (hb₂ : d₂.blocks = [b₂]) (hA : A.leafRoutes = [[]]) :
    PlainSiteEquivalent
      (blockNet [blockMerge (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])
        (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₁)
        (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)) b₂)])
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) :=
  fuseCut_single_blocks_plainSite hMGU fusionLaws d₂ h₂ d₁ h₁ hb₁ hb₂ hA

/-- **Three stars in a path: two generalised axioms execute to one star** (P5's
`compRep_ax_plainSite_blockMerge`, the laws discharged). -/
theorem compRep_ax_plainSite_blockMerge' {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂)
    {L₁ L₂ : List Formula} (hL₁ : GAxiom.sequent e₁ = L₁) (hL₂ : GAxiom.sequent e₂ = L₂)
    {k l : Nat} (hk : k < L₁.length) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) :
    PlainSiteEquivalent
      (blockNet [blockMerge (cutIdx (L₁.take k) (L₁.drop (k + 1)) (L₂.take l) (L₂.drop (l + 1)), [])
        (cutIdx (L₁.take k) (L₁.drop (k + 1)) (L₂.take l) (L₂.drop (l + 1)) + 1, [])
        (Block.move (permAddr (leftNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
          (L₁.drop (k + 1)))) (FusionExecution.axBlock e₁))
        (Block.move (permAddr (rightNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
          (L₁.drop (k + 1)))) (FusionExecution.axBlock e₂))])
      (compRep hMGU L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k) (L₁.drop (k + 1))
        (gStar e₂) (gStar e₁)) :=
  compRep_ax_plainSite_blockMerge hMGU fusionLaws h₁ h₂ hL₁ hL₂ hk hl hd

end DischargeExecution

/-! ## The discharged forms: P4, with Theorem W -/

section DischargeClosure

/-- **Closure of static fusion** (P4's `fuseClosed`, the laws and S = C discharged). -/
theorem fuseClosedW (hW : CellNets.WitnessOrthogonal) : FuseClosed :=
  fuseClosed hW fusionLaws @steps_cutForm_net

/-- **Closure of relocation** (P4's `actClosed`, the laws discharged). -/
theorem actClosedW (hW : CellNets.WitnessOrthogonal) : ActClosed :=
  actClosed hW fusionLaws

/-- **The static fusion of correct G-nets is a correct G-net** (P4's `GNet.fuseBlocks_gnet`, the
laws and S = C discharged). -/
theorem GNet.fuseBlocks_gnetW (hW : CellNets.WitnessOrthogonal) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      CondE (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) :=
  GNet.fuseBlocks_gnet hW fusionLaws @steps_cutForm_net N₂ N₁

/-- **The relocation of a correct G-net is a correct G-net** (P4's `GNet.actBlocks_gnet`, the laws
discharged). -/
theorem GNet.actBlocks_gnetW (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      CondE (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) :=
  GNet.actBlocks_gnet hW fusionLaws σ N

/-- **The static fusion of two G-nets, as a G-net**: a wrapper of P4's `GNet.fuse` at the
discharged closure. -/
noncomputable def GNet.fuseW (hW : CellNets.WitnessOrthogonal) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GNet (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) :=
  GNet.fuse (fuseClosedW hW) N₂ N₁

theorem GNet.fuseW_stars (hW : CellNets.WitnessOrthogonal) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    (GNet.fuseW hW N₂ N₁).stars = blockNet (GNet.fuseBlocks N₂ N₁) :=
  rfl

/-- **The relocated G-net**: a wrapper of P4's `GNet.act` at the discharged closure. -/
noncomputable def GNet.actW (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) : GNet (rootPlacement Γ' 0) :=
  GNet.act (actClosedW hW) σ N

theorem GNet.actW_stars (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    (GNet.actW hW σ N).stars = blockNet (GNet.actBlocks σ N) :=
  rfl

/-- **Static composition** (§3.7): a wrapper of P4's `compP` at the discharged closure and laws.
The primary definition is `compP`, whose closure and laws are arguments. -/
noncomputable def compPW (hW : CellNets.WitnessOrthogonal) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    NetP (Ψ₁ ++ A.dual :: Ψ₂) → NetP (Δ₁ ++ A :: Δ₂) → NetP (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  compP (fuseClosedW hW) fusionLaws A

theorem compPW_mk (hW : CellNets.WitnessOrthogonal) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    compPW hW A (NetP.mk N₂) (NetP.mk N₁) = NetP.mk (GNet.fuseW hW N₂ N₁) :=
  rfl

/-- **The action, statically**: a wrapper of P4's `actP` at the discharged closure and laws. -/
noncomputable def actPW (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') : NetP Γ → NetP Γ' :=
  actP (actClosedW hW) fusionLaws σ

theorem actPW_mk (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) :
    actPW hW σ (NetP.mk N) = NetP.mk (GNet.actW hW σ N) :=
  rfl

/-- **The class of the cut-free reducts of a derivation is that of each of them** (P4's
`FusionClosure.normalClass_eq`, `normalForm_equiv` and the laws discharged). -/
theorem FusionClosure.normalClass_eq' {Γ : List Formula} {D d : GDeriv Γ} (hd : d.CutFree)
    (h : GDeriv.Steps D d) : FusionClosure.normalClass D = DerivE.mk d hd :=
  FusionClosure.normalClass_eq @GDeriv.normalForm_equiv fusionLaws hd h

/-- **Two cut-free reducts of the cut-forms of equivalent operands are equivalent** (P4's
`cutForm_reducts_equiv`, the laws and S = C discharged). -/
theorem cutForm_reducts_equiv' {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {d₂ d₂' : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)} {h₂ : d₂.CutFree} {h₂' : d₂'.CutFree}
    {d₁ d₁' : GDeriv (Δ₁ ++ A :: Δ₂)} {h₁ : d₁.CutFree} {h₁' : d₁'.CutFree}
    (e₂ : GDeriv.Equiv d₂ d₂' h₂ h₂') (e₁ : GDeriv.Equiv d₁ d₁' h₁ h₁')
    {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : GDeriv.Steps (cutForm A d₂ d₁) d) (h' : GDeriv.Steps (cutForm A d₂' d₁') d') :
    GDeriv.Equiv d d' hd hd' :=
  cutForm_reducts_equiv fusionLaws @steps_cutForm_net e₂ e₁ hd hd' h h'

/-- **`compDS` is the class of every cut-free reduct of the cut-form of every pair of
representatives** (P4's `compDS_mk`, the laws and S = C discharged). -/
theorem compDS_mk' {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (h₂ : d₂.CutFree) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree)
    {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)} (hd : d.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d) :
    compDS A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd :=
  compDS_mk fusionLaws @steps_cutForm_net d₂ h₂ d₁ h₁ hd h

/-- **Two cut-free reducts of one cut-form are equivalent** (P4's `normalForm_equiv_cutForm`, the
laws and S = C discharged). -/
theorem normalForm_equiv_cutForm' {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂))
    (h₁ : d₁.CutFree) {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : GDeriv.Steps (cutForm A d₂ d₁) d) (h' : GDeriv.Steps (cutForm A d₂ d₁) d') :
    GDeriv.Equiv d d' hd hd' :=
  normalForm_equiv_cutForm fusionLaws @steps_cutForm_net d₂ h₂ d₁ h₁ hd hd' h h'

/-- **S = C on the quotients** (P4's `derivToNetS_compDS`, the laws, S = C and closure
discharged). -/
theorem derivToNetS_compDSW (hW : CellNets.WitnessOrthogonal) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    derivToNetS hW (compDS A x₂ x₁) = compPW hW A (derivToNetS hW x₂) (derivToNetS hW x₁) :=
  derivToNetS_compDS hW (fuseClosedW hW) fusionLaws @steps_cutForm_net A x₂ x₁

/-- **The action commutes with the static bijection** (P4's `derivToNetS_actD`, the laws and
closure discharged). -/
theorem derivToNetS_actDW (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (x : DerivE Γ) :
    derivToNetS hW (actD σ x) = actPW hW σ (derivToNetS hW x) :=
  derivToNetS_actD hW (actClosedW hW) fusionLaws σ x

/-- **The static correspondence, with the operations** (P4's `derivIsoS`, every hypothesis but
Theorem W discharged): a wrapper; the primary definition is `derivIsoS`. -/
noncomputable def derivIsoSW (hW : CellNets.WitnessOrthogonal) :
    StarIsoUnits Formula.dual DerivE NetP actD (actPW hW) compDS (compPW hW) identD
      (identP hW) :=
  derivIsoS hW (fuseClosedW hW) (actClosedW hW) fusionLaws @steps_cutForm_net

/-- **The static `∗`-polycategory with units** (P4's `netP_rightStarUnits`, every hypothesis but
Theorem W discharged). -/
theorem netP_rightStarUnitsW (hW : CellNets.WitnessOrthogonal) :
    RightStarPolycategoryUnits Formula.dual NetP (actPW hW) (compPW hW) (identP hW) :=
  netP_rightStarUnits hW (fuseClosedW hW) (actClosedW hW) fusionLaws

/-- **The cut-free G-derivations, with composition by cut elimination, as a `∗`-polycategory with
units** (P4's `derivArrowsS_rightStarUnits`, every hypothesis but Theorem W discharged). -/
theorem derivArrowsS_rightStarUnitsW (hW : CellNets.WitnessOrthogonal) :
    RightStarPolycategoryUnits Formula.dual DerivE actD compDS identD :=
  derivArrowsS_rightStarUnits hW (fuseClosedW hW) (actClosedW hW) fusionLaws @steps_cutForm_net

end DischargeClosure

/-! ## The interpretation of derivations with cuts (§6.3) -/

section Interpretation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every derivation has a cut-free derivation with the same interpretation and a
presentation-equivalent static net.** By induction: the `⅋`, `⊗` and exchange clauses of the
interpretation and of the static net are compositional; at a cut, the cut-free derivations of the
premises are cut against each other and reduced (weak normalisation), the reduct's net presents the
static fusion (`Steps.sblocks`), and the interpretation of the cut is the class of the executed
composite (`homComp_cls`), which the static fusion presents (C = E). -/
theorem GDeriv.exists_cutFree_interp : ∀ {Γ : List Formula} (D : GDeriv Γ),
    ∃ e : GDeriv Γ, e.CutFree ∧ BlocksPresEquiv D.sblocks e.blocks ∧
      D.interp hMGU = e.interp hMGU
  | _, .ax e h => ⟨.ax e h, trivial, fusionLaws.presEquiv_refl _, rfl⟩
  | _, .par D => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      refine ⟨.par e, he, FusionClosure.bpe_map_move parAddr hb, ?_⟩
      show parHom hMGU (D.interp hMGU) = parHom hMGU (e.interp hMGU)
      rw [hi]
  | _, .tensor D D' => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      obtain ⟨e', he', hb', hi'⟩ := GDeriv.exists_cutFree_interp D'
      refine ⟨.tensor e e', ⟨he, he'⟩, FusionClosure.bpe_append (FusionClosure.bpe_map_move _ hb)
        (FusionClosure.bpe_map_move _ hb'), ?_⟩
      show tensorHom hMGU (D.interp hMGU) (D'.interp hMGU) =
        tensorHom hMGU (e.interp hMGU) (e'.interp hMGU)
      rw [hi, hi']
  | _, .exch Γ D => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      refine ⟨.exch Γ e, he, FusionClosure.bpe_map_move _ hb, ?_⟩
      show homAct _ (exchIso Γ _ _ _) (D.interp hMGU) = homAct _ (exchIso Γ _ _ _) (e.interp hMGU)
      rw [hi]
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) D D' => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      obtain ⟨e', he', hb', hi'⟩ := GDeriv.exists_cutFree_interp D'
      obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (GDeriv.cut e e')
      have hsd : BlocksPresEquiv (fuseCut A [] Δ [] Γ e'.blocks e.blocks) d.blocks := by
        have h := hs.sblocks'
        rwa [GDeriv.sblocks_cut, GDeriv.sblocks_eq_blocks e he, GDeriv.sblocks_eq_blocks e' he',
          GDeriv.sblocks_eq_blocks d hd] at h
      have hcut : BlocksPresEquiv (fuseCut A [] Δ [] Γ D'.sblocks D.sblocks) d.blocks :=
        fusionLaws.presEquiv_trans _ _ _ (FusionClosure.fuseCut_congr fusionLaws hb' hb) hsd
      refine ⟨d, hd, hcut, ?_⟩
      obtain ⟨k, ek⟩ := e.interp_eq_net hMGU he
      obtain ⟨k', ek'⟩ := e'.interp_eq_net hMGU he'
      obtain ⟨kd, ed⟩ := d.interp_eq_net hMGU hd
      show cutHom hMGU (D.interp hMGU) (D'.interp hMGU) = d.interp hMGU
      rw [hi, hi', ← ek, ← ek', ← ed]
      unfold cutHom
      rw [homComp_cls, homAct_ofEq]
      apply (signTestedOver_closed hMGU).laws.cls_eq
      exact (fuseCut_blocks_plainSite_compRep' hMGU (A := A) (Ψ₁ := []) (Ψ₂ := Δ) (Δ₁ := [])
        (Δ₂ := Γ) e' he' e he).symm.trans
        (PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ hsd))

/-- **The interpretation of a derivation with cuts is the class of its static net** (design §6.3),
an equality in Shulman's hom-set, so up to `~ps`, as `GDeriv.interp_eq_net` for cut-free
derivations. -/
theorem GDeriv.interp_eq_snet {Γ : List Formula} (D : GDeriv Γ) :
    ∃ h : SignTestedOver (rootPlacement Γ 0) D.snet,
      (signTestedOver_closed hMGU).laws.cls h = D.interp hMGU := by
  obtain ⟨e, he, hb, hi⟩ := D.exists_cutFree_interp hMGU
  obtain ⟨h, eh⟩ := e.interp_eq_net hMGU he
  have hps : PlainSiteEquivalent e.net D.snet :=
    PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ (fusionLaws.presEquiv_symm _ _ hb))
  exact ⟨(signTestedOver_closed hMGU).congr hps h,
    ((signTestedOver_closed hMGU).laws.cls_eq _ _ hps.symm).trans (eh.trans hi.symm)⟩

/-- **Derivations with presentation-equivalent static nets have one interpretation**:
`interp_eq_snet` twice and `cls_eq`. -/
theorem GDeriv.interp_eq_of_sblocks {Γ : List Formula} {D D' : GDeriv Γ}
    (h : BlocksPresEquiv D.sblocks D'.sblocks) : D.interp hMGU = D'.interp hMGU := by
  obtain ⟨k, ek⟩ := D.interp_eq_snet hMGU
  obtain ⟨k', ek'⟩ := D'.interp_eq_snet hMGU
  rw [← ek, ← ek']
  exact (signTestedOver_closed hMGU).laws.cls_eq _ _
    (PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ h))

/-- **A rule keeps the interpretation** (design §6.3): the static net is kept (P3), and
`interp_eq_snet`. No stellar law is proved per rule. -/
theorem GDeriv.CutRed.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.CutRed D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_sblocks hMGU h.sblocks'

/-- **One step keeps the interpretation, in any context** (design §6.3). -/
theorem GDeriv.Step.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_sblocks hMGU h.sblocks'

/-- **Reduction sequences keep the interpretation** (design §6.3). -/
theorem GDeriv.Steps.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_sblocks hMGU h.sblocks'

end Interpretation

/-! ## Composition three ways (§7.1) -/

section ThreeWay

variable {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **Composition three ways, the static part** (design §7.1). For cut-free `d₂` and `d₁`: the
cut-form has a cut-free reduct (S exists); any two cut-free reducts are `GDeriv.Equiv`; and the net
of each presents the static fusion of the operands' nets (S = C). Nothing executes. -/
theorem composition_static (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    (∃ d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂), d.CutFree ∧ GDeriv.Steps (cutForm A d₂ d₁) d) ∧
      (∀ (d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)) (hd : d.CutFree) (hd' : d'.CutFree),
        GDeriv.Steps (cutForm A d₂ d₁) d → GDeriv.Steps (cutForm A d₂ d₁) d' →
          GDeriv.Equiv d d' hd hd') ∧
      ∀ d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂), d.CutFree → GDeriv.Steps (cutForm A d₂ d₁) d →
        d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)) :=
  ⟨GDeriv.exists_cutFree_steps _, fun _ _ hd hd' h h' => GDeriv.normalForm_equiv' hd hd' h h',
    fun _ hd h => steps_cutForm_net' d₂ h₂ d₁ h₁ hd h⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Composition three ways, with `hMGU`** (design §7.1). The static fusion of the operands'
nets is `~ps` their executed composite (C = E); and the executed composition of the classes is the
class of every cut-free reduct of the cut-form (S = E). S = E follows from S = C and C = E: the
net of the reduct is `~ps` the executed composite, whose class is the composite of the
interpretations (`homComp_cls`), which is the interpretation of the cut-form
(`GDeriv.interp_cutForm`). -/
theorem composition_execution (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    PlainSiteEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks))
        (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) ∧
      ∀ (d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)) (hd : d.CutFree), GDeriv.Steps (cutForm A d₂ d₁) d →
        compD hMGU A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd := by
  refine ⟨fuseCut_blocks_plainSite_compRep' hMGU d₂ h₂ d₁ h₁, fun d hd h => ?_⟩
  apply compD_eq_cut_of_interp hMGU d₂ h₂ d₁ h₁ hd
  obtain ⟨k, ek⟩ := d.interp_eq_net hMGU hd
  obtain ⟨k₂, ek₂⟩ := d₂.interp_eq_net hMGU h₂
  obtain ⟨k₁, ek₁⟩ := d₁.interp_eq_net hMGU h₁
  rw [GDeriv.interp_cutForm, ← ek, ← ek₂, ← ek₁, homComp_cls]
  apply (signTestedOver_closed hMGU).laws.cls_eq
  exact (PlainSiteEquivalent.of_equivalent (steps_cutForm_net' d₂ h₂ d₁ h₁ hd h)).trans
    (fuseCut_blocks_plainSite_compRep' hMGU d₂ h₂ d₁ h₁)

end ThreeWay

/-! ## On the quotients (§7.2) -/

section Quotients

/-- **The rays of a G-net are site rays, so none is plain.** -/
theorem GNet.stars_not_plain {Θ : Placement} (N : GNet Θ) {k p : Nat} {x : Term signature}
    (hx : N.stars.rayRef k p = some x) : ¬ PlainTerm x := by
  obtain ⟨ℓ, t, -, -, rfl⟩ := N.side.side.isSiteRay hx
  exact siteRay_not_plain

/-- **Forgetting the sites of plain rays leaves a G-net unchanged** (`forgetSite_of_not_plain`). -/
theorem GNet.mapRays_forgetSite {Θ : Placement} (N : GNet Θ) :
    N.stars.mapRays FrozenCutRelocation.forgetSite = N.stars :=
  TranscendentalSyntax.MLL.mapRays_eq_self fun r =>
    FrozenCutRelocation.forgetSite_of_not_plain (N.stars_not_plain r.rayRef_eq)

/-- **On G-nets, presentation equivalence of the stars is `~E`**, statically: `~E` is `~ps`
(`GNet.sameErased_iff`), and `~ps` forgets only the sites of plain rays, of which a G-net has
none. -/
theorem GNet.presentationEquivalent_iff_sameErased {Θ : Placement} (N N' : GNet Θ) :
    N.stars.PresentationEquivalent N'.stars ↔ SameErased N.stars N'.stars := by
  rw [GNet.sameErased_iff]
  show _ ↔ (N.stars.mapRays FrozenCutRelocation.forgetSite).PresentationEquivalent
    (N'.stars.mapRays FrozenCutRelocation.forgetSite)
  rw [N.mapRays_forgetSite, N'.mapRays_forgetSite]

/-- **`NetP` is `NetE`**, statically: the identity on G-nets, between the two quotients. -/
def netPToE {Γ : List Formula} : NetP Γ → NetE Γ :=
  Quotient.lift (fun N => Quotient.mk (gnetSetoid Γ) N)
    fun _ _ h => Quotient.sound ((GNet.presentationEquivalent_iff_sameErased _ _).1 h)

/-- **Its inverse**, the identity on G-nets the other way. -/
def netEToP {Γ : List Formula} : NetE Γ → NetP Γ :=
  Quotient.lift (fun N => NetP.mk N)
    fun _ _ h => Quotient.sound ((GNet.presentationEquivalent_iff_sameErased _ _).2 h)

theorem netPToE_mk {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    netPToE (NetP.mk N) = Quotient.mk (gnetSetoid Γ) N :=
  rfl

theorem netEToP_netPToE {Γ : List Formula} (x : NetP Γ) : netEToP (netPToE x) = x :=
  NetP.ind (fun _ => rfl) x

theorem netPToE_netEToP {Γ : List Formula} (y : NetE Γ) : netPToE (netEToP y) = y :=
  Quotient.ind (motive := fun y => netPToE (netEToP y) = y) (fun _ => rfl) y

/-- **The static identities are the executed ones**, statically: both are the canonical identity
up to `~E` (`net_identDeriv`, `GNet.ident_sameErased`). -/
theorem identP_eq_identN (hW : CellNets.WitnessOrthogonal) (A : Formula) :
    netPToE (identP hW A) = identN A := by
  apply Quotient.sound
  show SameErased (identDeriv A).net (GNet.ident A).stars
  rw [net_identDeriv]
  exact (GNet.ident_sameErased A).symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **C = E on the quotients** (design §6.1, §7.2): through the identification, static composition
is the executed composition. -/
theorem compP_eq_compN (hW : CellNets.WitnessOrthogonal) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (x₂ : NetP (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : NetP (Δ₁ ++ A :: Δ₂)) :
    netPToE (compPW hW A x₂ x₁) = compN hMGU A (netPToE x₂) (netPToE x₁) := by
  induction x₂ using NetP.ind with | h N₂ => ?_
  induction x₁ using NetP.ind with | h N₁ => ?_
  apply Quotient.sound
  show SameErased (blockNet (GNet.fuseBlocks N₂ N₁)) (GNet.ofSignTested _ _).stars
  exact (SameErased.of_equivalent (fuseCut_presents_compRep' hMGU N₂ N₁)).trans
    (GNet.ofSignTested_sameErased _ _).symm

/-- **The static action is the executed one**: relocating the blocks of the cells is naming the
stars (`named_blockNet`), up to `~E`. -/
theorem actP_eq_actN (hW : CellNets.WitnessOrthogonal) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (x : NetP Γ) : netPToE (actPW hW σ x) = actN hMGU σ (netPToE x) := by
  induction x using NetP.ind with | h N => ?_
  apply Quotient.sound
  show SameErased (blockNet (GNet.actBlocks σ N)) (GNet.ofSignTested _ _).stars
  refine SameErased.trans ?_ (GNet.ofSignTested_sameErased _ _).symm
  have hbs := FusionExecution.blocks_lt_of_gnet
    (N := N.ofPresentationEquivalent (FusionExecution.cells_presents _ N)) rfl
  unfold GNet.actBlocks
  rw [← FusionExecution.named_blockNet σ.fst σ.nodup hbs]
  exact sameErased_named (SameErased.of_equivalent (FusionExecution.cells_presents _ N)).symm

/-- **The static bijection is the executed one**: the G-net of a derivation, statically and through
the interpretation, has the net for stars (`GDeriv.gnet_eq_gnetStatic`). -/
theorem netPToE_derivToNetS (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} (x : DerivE Γ) :
    netPToE (derivToNetS hW x) = derivToNet hMGU x := by
  induction x using DerivE.ind with | h d hd => ?_
  show Quotient.mk _ (d.gnetStatic_of hW hd) = Quotient.mk _ (d.gnet hMGU hd)
  rw [GDeriv.gnet_eq_gnetStatic hMGU hW d hd]

/-- **The static `∗`-polycategory is the executed one** (design §7.2): the identity on G-nets is
an isomorphism of `NetP`, with static composition, relocation and identities, onto `NetE`, with the
wired cut, naming and `GNet.ident`. -/
noncomputable def netIsoPE (hW : CellNets.WitnessOrthogonal) :
    StarIsoUnits Formula.dual NetP NetE (actPW hW) (actN hMGU) (compPW hW) (compN hMGU)
      (identP hW) identN where
  toFun := netPToE
  invFun := netEToP
  left_inv := netEToP_netPToE
  right_inv := netPToE_netEToP
  map_act := fun σ a => actP_eq_actN hMGU hW σ a
  map_comp := fun A _ _ _ _ g f => compP_eq_compN hMGU hW A g f
  map_ident := identP_eq_identN hW

/-- **S = E on the quotients** (design §7.2): composition by cut elimination is the composition by
reconstruction through the interpretation. `compDS_mk'` (static) and `composition_execution`
(S = E) for one cut-free reduct of the cut-form. -/
theorem compDS_eq_compD (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    compDS A x₂ x₁ = compD hMGU A x₂ x₁ := by
  induction x₂ using DerivE.ind with | h d₂ h₂ => ?_
  induction x₁ using DerivE.ind with | h d₁ h₁ => ?_
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  rw [compDS_mk' d₂ h₂ d₁ h₁ hd hs, (composition_execution hMGU d₂ h₂ d₁ h₁).2 d hd hs]

end Quotients

end TranscendentalSyntax.MLL.ProbeMultiplicative
