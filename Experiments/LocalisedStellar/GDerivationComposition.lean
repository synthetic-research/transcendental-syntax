import Experiments.LocalisedStellar.GNetCompositionLaws

/-!
# The localised stellar model: composition on G-derivations, by cut elimination

**The cut-free G-derivations up to `GDeriv.Equiv`** (`DerivE`, through `derivSetoid`), with three
operations defined syntactically.
- **Composition by cut elimination** (`derivCompE`): the class of a cut-free reduct of the cut-form
  of representatives, the representatives and the reduct chosen (weak normalisation,
  `GDeriv.exists_cutFree_steps`). Its definition uses only syntax: representatives, the cut-form and
  the reduction steps; no fusion, no net and no execution.
- **The action** (`derivActE`): the exchange word of a word realising the permutation. It is well
  defined by A2's kernel in its static form (`GDeriv.net_presentationEquivalent_iff`), as an
  exchange relocates the net (`GDeriv.net_exch`); its definition holds that proof.
- **The identities** (`derivIdentE`): the class of the identity derivation (`identDeriv`).

**The normal forms** (`GDeriv.normalForm_equiv`): two cut-free reducts of one derivation are
`GDeriv.Equiv`. Their nets present one static net (`GDeriv.Steps.staticBlocks`,
`GDeriv.staticBlocks_eq_blocks`), and A2's static kernel concludes. No confluence, no execution and
no `hMGU`. So the class of the cut-free reducts of any derivation is well defined
(`GDerivationComposition.normalClass_eq`).
- **Its dependence on correctness.** The proofs through A2's kernel (`GDeriv.normalForm_equiv`,
  `cutForm_reducts_equiv`, and the well-definedness of `derivActE` and `derivToNetS`) reach the
  definition of correctness (`CellNets.Correct`): the kernel is package 6's Theorem K for G
  (`CellNets.proofIdentity`, through `CellNets.commutationLayer` and
  `CellNets.ODeriv.equiv_of_cells_perm`, which reads `CellNets.ODeriv.Of.net`). This is a
  dependence of supporting proofs on the definition of correctness, not on sequentialisation or
  execution. The definitions of `DerivE`, `derivCompE` and `derivIdentE` do not have it.

**`derivCompE` is the class of every cut-free reduct of the cut-form of every pair of
representatives** (`derivCompE_mk`): S = C for both reducts, F0′ and F1′ for the operands, and A2's
static kernel (`cutForm_reducts_equiv`). So the well-definedness of `derivCompE` goes through the
static net, while its definition stays syntactic.

**The static bijection** (`derivToNetS`, `[d] ↦ [d.net]`): well defined and injective by A2's
kernel, onto by sequentialisation (`GNet.exists_gderiv_net'`). It carries `derivCompE` to
`netCompP` (`derivToNetS_derivCompE`, S = C), `derivActE` to `netActP` (`derivToNetS_derivActE`, an
exchange word relocates the blocks) and `derivIdentE` to `netIdentP` (literally). So it is an
isomorphism of the operations (`derivIsoS : StarIsoUnits …`), with no `hMGU`, and the laws of
`NetP` transfer to the derivations with composition by cut elimination
(`derivArrows_rightStarUnits`).

**Composition three ways, the static part** (`composition_static`): for cut-free operands, the
cut-form has a cut-free reduct, any two cut-free reducts are `GDeriv.Equiv`, and the net of each
presents the static fusion of the operands' nets (S = C). Nothing executes.

**Hypotheses.** None on fusion (`fusionLaws`), none for S = C (`steps_cutForm_net`) and none for the
normal forms (`GDeriv.normalForm_equiv`, here); Theorem W is held by the static G-net of a
derivation (`GDeriv.gnetStatic`). Closure stays a parameter (`hC : FuseClosed`, `hA : ActClosed`)
of the statements about `netCompP` and `netActP` and of those proved through them, instantiated by
`fuseClosed` and `actClosed`.

**Independence.** Static: no execution, no interpretation and no `hMGU`. The definition of
`derivCompE` uses no fusion (and `netCompP`'s, in `LocalisedStellar.GNetStaticComposition`, no
reduction). The module imports `LocalisedStellar.GNetCompositionLaws` only.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNetCompositionLaws`, through its definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryFusionClosure.lean` (its section on `compDS` and `derivArrowsS_rightStarUnits`),
`Probe/PolycategoryCorrespondence.lean` (`DerivE`, the nets of exchanges, `actD` and `identD`),
`Probe/PolycategoryStaticNetCuts.lean` (`GDeriv.normalForm_equiv`) and
`Probe/PolycategoryCompositionThreeWay.lean` (`composition_static`), of branch
`research/c3-v0-multiplicative` at a415129, unchanged but for these:
- the names:
  - `compDS`, `actD` and `identD` are `derivCompE`, `derivActE` and `derivIdentE`, in every name
    made from them (`derivCompE_mk`, `derivActE_mk`, `derivToNetS_derivCompE`,
    `derivToNetS_derivActE`, `derivToNetS_derivIdentE`);
  - `derivArrowsS_rightStarUnits` is `derivArrows_rightStarUnits`; `derivIsoS` keeps its name;
  - the probe's namespace `FusionClosure` is `GDerivationComposition` (`repOf`, `mk_repOf`,
    `reductOf`, `reductOf_cutFree`, `steps_reductOf`, `normalClass`, `normalClass_eq`);
  - `compP`, `actP`, `identP`, `sblocks`, `pe_*` and `bpe_map_move` are the names of
    `LocalisedStellar.GNetStaticComposition` and `LocalisedStellar.GStaticNetsWithCuts`, and
    `main`'s names of the lemmas used (`exch_movesPlacement`, `movesPlacement_root`,
    `rename_relocateRay`);
- the hypotheses are discharged: `hF : FusionLaws` (the laws), `hSC : StepsCutFormNetStmt` (S = C,
  `steps_cutForm_net`) and `hNF : NormalFormEquivStmt` (`GDeriv.normalForm_equiv`) are dropped
  from every statement, and `hW : CellNets.WitnessOrthogonal` from `derivToNetS` and its companions,
  `derivToNetS_derivCompE`, `derivToNetS_derivActE`, `derivToNetS_derivIdentE`, `derivIsoS` and
  `derivArrows_rightStarUnits`, with `GDeriv.gnetStatic` for the probe's `GDeriv.gnetStatic_of hW`;
- `composition_static` uses `GDeriv.normalForm_equiv` and `steps_cutForm_net` for the probe's
  primed (discharged) forms;
- docstrings no longer cite research sections or packages; the lines over 100 characters are
  rewrapped; the header is new.

**Scope.** Cut-free G-derivations up to `GDeriv.Equiv`, and G-nets at root placements up to
presentation. No semantics is stated here: the interpretation of `derivCompE` is package 8's PR 8H.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar GNetStaticComposition

/-! ## The cut-free derivations up to `GDeriv.Equiv` -/

section Quotient

/-- **`GDeriv.Equiv` on the cut-free G-derivations of `Γ`**, an equivalence: `GEquiv` contains
the identity (`GEquiv.refl`) and is generated with symmetry and transitivity. -/
def derivSetoid (Γ : List Formula) : Setoid {d : GDeriv Γ // d.CutFree} where
  r d d' := GDeriv.Equiv d.1 d'.1 d.2 d'.2
  iseqv := ⟨fun _ => GEquiv.refl _, fun h => GEquiv.symm h, fun h h' => GEquiv.trans h h'⟩

/-- **The cut-free G-derivations of `Γ` up to `GDeriv.Equiv`.** -/
def DerivE (Γ : List Formula) : Type := Quotient (derivSetoid Γ)

/-- **The class of a cut-free derivation.** -/
def DerivE.mk {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) : DerivE Γ :=
  Quotient.mk (derivSetoid Γ) ⟨d, hd⟩

theorem DerivE.mk_eq_iff {Γ : List Formula} {d d' : GDeriv Γ} {hd : d.CutFree}
    {hd' : d'.CutFree} : DerivE.mk d hd = DerivE.mk d' hd' ↔ GDeriv.Equiv d d' hd hd' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim]
theorem DerivE.ind {Γ : List Formula} {P : DerivE Γ → Prop}
    (h : ∀ (d : GDeriv Γ) (hd : d.CutFree), P (DerivE.mk d hd)) (x : DerivE Γ) : P x :=
  Quotient.ind (fun d => h d.1 d.2) x

end Quotient

/-! ## The action: exchange words -/

section Action

theorem GDeriv.net_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).net = d.net := by
  subst h
  rfl

/-- **The net of an exchange is the premise's net, named by the exchange** (the exchange case of
Proposition I, `GDeriv.axStars_equiv_net`). -/
theorem GDeriv.net_exch {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ₀ ++ A :: B :: Δ)) (hd : d.CutFree) :
    (GDeriv.exch Γ₀ d).net = named (exchIso Γ₀ A B Δ).pos d.net := by
  have hm := exch_movesPlacement Γ₀ A B Δ
  have hQ : ((exchIso Γ₀ A B Δ).pos).length = (Γ₀ ++ A :: B :: Δ).length := by
    rw [← List.length_map (f := Prod.fst), (exchIso Γ₀ A B Δ).fst]
  have h₁ : (named (exchIso Γ₀ A B Δ).pos) d.net = (GDeriv.exch Γ₀ d).net :=
    relocate_blocks fun b hb c hc => by
      have hlt := GDeriv.blocks_lt d hd b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      have hk : k < ((exchIso Γ₀ A B Δ).pos).length := hQ ▸ hlt
      rw [movesPlacement_root hm hlt (c' := (((exchIso Γ₀ A B Δ).pos)[k].1,
        ((((exchIso Γ₀ A B Δ).pos)[k].2, []) : SequentVertex)))
        (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk]) π]
      simp [permAddr, List.getElem?_eq_getElem hk]
  exact h₁.symm

/-- **An exchange keeps the nets equal up to presentation**: a naming is a relocation. -/
theorem GDeriv.net_exch_congr {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    {d d' : GDeriv (Γ₀ ++ A :: B :: Δ)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : d.net.PresentationEquivalent d'.net) :
    (GDeriv.exch Γ₀ d).net.PresentationEquivalent (GDeriv.exch Γ₀ d').net := by
  obtain ⟨e⟩ := h
  rw [GDeriv.net_exch d hd, GDeriv.net_exch d' hd']
  exact ⟨mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_relocateRay π.forward t) e⟩

theorem GDeriv.net_exchAt_congr (i : Nat) {L : List Formula} {d d' : GDeriv L}
    (hd : d.CutFree) (hd' : d'.CutFree) (h : d.net.PresentationEquivalent d'.net) :
    (d.exchAt i).net.PresentationEquivalent (d'.exchAt i).net := by
  by_cases hi : i + 1 < L.length
  · simp only [GDeriv.exchAt, dite_eq_left hi]
    rw [GDeriv.net_cast, GDeriv.net_cast]
    exact GDeriv.net_exch_congr (GDeriv.cutFree_cast _ hd) (GDeriv.cutFree_cast _ hd')
      (by rw [GDeriv.net_cast, GDeriv.net_cast]; exact h)
  · simp only [GDeriv.exchAt, dite_eq_right hi]
    rw [GDeriv.net_cast, GDeriv.net_cast]
    exact h

theorem GDeriv.net_exchWord_congr : ∀ (V : Coxeter.Word) {L : List Formula} {d d' : GDeriv L},
    d.CutFree → d'.CutFree → d.net.PresentationEquivalent d'.net →
      (d.exchWord V).net.PresentationEquivalent (d'.exchWord V).net
  | [], _, _, _, _, _, h => h
  | i :: V, _, _, _, hd, hd', h =>
      GDeriv.net_exchAt_congr i (GDeriv.cutFree_exchWord V hd) (GDeriv.cutFree_exchWord V hd')
        (GDeriv.net_exchWord_congr V hd hd' h)

/-- **The action, syntactically**: the exchange word of a word realising the permutation. Well
defined by A2's kernel in its static form (`GDeriv.net_presentationEquivalent_iff`), as an
exchange relocates the net (`GDeriv.net_exch`). No `hMGU`. -/
noncomputable def derivActE {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : DerivE Γ → DerivE Γ' :=
  Quotient.lift (fun d => DerivE.mk ((d.1.exchWord (wordOf σ)).cast (wordOf_spec σ).1)
      (GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ d.2)))
    fun d d' e => DerivE.mk_eq_iff.2 ((GDeriv.net_presentationEquivalent_iff _ _ _ _).1 (by
      rw [GDeriv.net_cast, GDeriv.net_cast]
      exact GDeriv.net_exchWord_congr _ d.2 d'.2
        ((GDeriv.net_presentationEquivalent_iff _ _ d.2 d'.2).2 e)))

theorem derivActE_mk {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (d : GDeriv Γ) (hd : d.CutFree) :
    derivActE σ (DerivE.mk d hd) = DerivE.mk ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1)
      (GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)) := rfl

end Action

/-! ## The identities -/

section Identity

/-- **The identities, syntactically**: the class of the identity derivation. -/
def derivIdentE (A : Formula) : DerivE [A, A.dual] :=
  DerivE.mk (identDeriv A) (identDeriv_cutFree A)

end Identity

/-! ## The normal forms -/

section NormalForms

/-- **Two cut-free reducts of one derivation are equivalent**: their nets present one
static net, and A2's static kernel concludes. No confluence, no execution and no `hMGU`. -/
theorem GDeriv.normalForm_equiv {Γ : List Formula} {D d d' : GDeriv Γ}
    (hd : d.CutFree) (hd' : d'.CutFree) (h : GDeriv.Steps D d) (h' : GDeriv.Steps D d') :
    GDeriv.Equiv d d' hd hd' := by
  have e := fusionLaws.presEquiv_trans _ _ _ (fusionLaws.presEquiv_symm _ _ (h.staticBlocks))
    (h'.staticBlocks)
  rw [GDeriv.staticBlocks_eq_blocks d hd, GDeriv.staticBlocks_eq_blocks d' hd'] at e
  exact (GDeriv.net_presentationEquivalent_iff d d' hd hd').1 (fusionLaws.bridge _ _ e)

end NormalForms

/-! ## Composition by cut elimination on `DerivE`, and the static bijection -/

section CompDS

/-- **A representative of a class**, chosen (core Lean has no `Quotient.out`). -/
noncomputable def GDerivationComposition.repOf {α : Type} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

theorem GDerivationComposition.mk_repOf {α : Type} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (GDerivationComposition.repOf q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- **A cut-free reduct of a derivation**, chosen through weak normalisation
(`GDeriv.exists_cutFree_steps`). -/
noncomputable def GDerivationComposition.reductOf {Γ : List Formula} (D : GDeriv Γ) : GDeriv Γ :=
  Classical.choose (GDeriv.exists_cutFree_steps D)

theorem GDerivationComposition.reductOf_cutFree {Γ : List Formula} (D : GDeriv Γ) :
    (GDerivationComposition.reductOf D).CutFree :=
  (Classical.choose_spec (GDeriv.exists_cutFree_steps D)).1

theorem GDerivationComposition.steps_reductOf {Γ : List Formula} (D : GDeriv Γ) :
    GDeriv.Steps D (GDerivationComposition.reductOf D) :=
  (Classical.choose_spec (GDeriv.exists_cutFree_steps D)).2

/-- **The class of the cut-free reducts of a derivation**, the reduct chosen through weak
normalisation. By `GDeriv.normalForm_equiv`, it is the class of every cut-free reduct
(`normalClass_eq`). -/
noncomputable def GDerivationComposition.normalClass {Γ : List Formula} (D : GDeriv Γ) : DerivE Γ :=
  DerivE.mk (GDerivationComposition.reductOf D) (GDerivationComposition.reductOf_cutFree D)

theorem GDerivationComposition.normalClass_eq
    {Γ : List Formula} {D d : GDeriv Γ} (hd : d.CutFree) (h : GDeriv.Steps D d) :
    GDerivationComposition.normalClass D = DerivE.mk d hd :=
  DerivE.mk_eq_iff.2 (GDeriv.normalForm_equiv _ hd (GDerivationComposition.steps_reductOf D) h)

/-- **Composition on `DerivE`, by syntactic cut elimination**: the class of a cut-free
reduct of the cut-form of representatives, the reduct chosen through weak normalisation. The
definition uses only syntax: representatives, the cut-form and the reduction steps; no fusion, no
net and no execution. That the class is that of any cut-free reduct of the cut-form of any
representatives is `derivCompE_mk`, which is static. -/
noncomputable def derivCompE (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    DerivE (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  GDerivationComposition.normalClass (cutForm A (GDerivationComposition.repOf x₂).1
    (GDerivationComposition.repOf x₁).1)

/-- **Two cut-free reducts of the cut-forms of equivalent operands are equivalent**: S = C for
both, F0′ and F1′ for the operands, and A2's static kernel. -/
theorem cutForm_reducts_equiv {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {d₂ d₂' : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)} {h₂ : d₂.CutFree}
    {h₂' : d₂'.CutFree} {d₁ d₁' : GDeriv (Δ₁ ++ A :: Δ₂)} {h₁ : d₁.CutFree} {h₁' : d₁'.CutFree}
    (e₂ : GDeriv.Equiv d₂ d₂' h₂ h₂') (e₁ : GDeriv.Equiv d₁ d₁' h₁ h₁')
    {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : GDeriv.Steps (cutForm A d₂ d₁) d) (h' : GDeriv.Steps (cutForm A d₂' d₁') d') :
    GDeriv.Equiv d d' hd hd' := by
  apply (GDeriv.net_presentationEquivalent_iff d d' hd hd').1
  have p₂ := (GDeriv.net_presentationEquivalent_iff d₂ d₂' h₂ h₂').2 e₂
  have p₁ := (GDeriv.net_presentationEquivalent_iff d₁ d₁' h₁ h₁').2 e₁
  have hb := fuseCut_congr (A := A) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂)
    (fusionLaws.decode _ _ p₂) (fusionLaws.decode _ _ p₁)
  exact presentationEquivalent_trans (steps_cutForm_net d₂ h₂ d₁ h₁ hd h)
    (presentationEquivalent_trans (fusionLaws.bridge _ _ hb) (presentationEquivalent_symm
      (steps_cutForm_net d₂' h₂' d₁' h₁' hd' h')))

/-- **`derivCompE` is the class of any cut-free reduct of the cut-form of any representatives**
(static: S = C, the laws of fusion and A2's kernel). -/
theorem derivCompE_mk {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d) :
    derivCompE A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd := by
  apply DerivE.mk_eq_iff.2
  have e₂ : GDeriv.Equiv (GDerivationComposition.repOf (DerivE.mk d₂ h₂)).1 d₂
      (GDerivationComposition.repOf (DerivE.mk d₂ h₂)).2 h₂ :=
    Quotient.exact (GDerivationComposition.mk_repOf (DerivE.mk d₂ h₂))
  have e₁ : GDeriv.Equiv (GDerivationComposition.repOf (DerivE.mk d₁ h₁)).1 d₁
      (GDerivationComposition.repOf (DerivE.mk d₁ h₁)).2 h₁ :=
    Quotient.exact (GDerivationComposition.mk_repOf (DerivE.mk d₁ h₁))
  exact cutForm_reducts_equiv e₂ e₁ _ hd (GDerivationComposition.steps_reductOf _) h

/-- **`GDeriv.normalForm_equiv` at the cut-forms follows from S = C** and A2's kernel: two cut-free
reducts of one cut-form are equivalent. -/
theorem normalForm_equiv_cutForm {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (hd' : d'.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d)
    (h' : GDeriv.Steps (cutForm A d₂ d₁) d') : GDeriv.Equiv d d' hd hd' :=
  cutForm_reducts_equiv (h₂ := h₂) (h₂' := h₂) (h₁ := h₁) (h₁' := h₁) (GEquiv.refl _)
    (GEquiv.refl _) hd hd' h h'

/-- **The class of a cut-free derivation in `NetP`**: its static G-net, whose stars are its net. -/
def derivToNetS {Γ : List Formula} : DerivE Γ → NetP Γ :=
  Quotient.lift (fun d => NetP.mk (GDeriv.gnetStatic d.1 d.2))
    fun d d' e => Quotient.sound ((GDeriv.net_presentationEquivalent_iff d.1 d'.1 d.2 d'.2).2 e)

theorem derivToNetS_mk {Γ : List Formula} (d : GDeriv Γ)
    (hd : d.CutFree) : derivToNetS (DerivE.mk d hd) = NetP.mk (GDeriv.gnetStatic d hd) :=
  rfl

/-- **Injective: A2's static kernel.** -/
theorem derivToNetS_injective {Γ : List Formula} :
    Function.Injective (derivToNetS (Γ := Γ)) := fun a b =>
  Quotient.inductionOn₂ a b fun d d' h =>
    Quotient.sound ((GDeriv.net_presentationEquivalent_iff d.1 d'.1 d.2 d'.2).1 (Quotient.exact h))

/-- **Surjective: sequentialisation** (`GNet.exists_gderiv_net'`), over every list. -/
theorem derivToNetS_surjective {Γ : List Formula} :
    Function.Surjective (derivToNetS (Γ := Γ)) := fun n =>
  Quotient.inductionOn n fun N => by
    obtain ⟨d, hd, e⟩ := GNet.exists_gderiv_net' N
    exact ⟨DerivE.mk d hd, Quotient.sound e⟩

/-- **The inverse**: a chosen cut-free derivation whose net presents the G-net. -/
noncomputable def netToDerivS {Γ : List Formula} (n : NetP Γ) :
    DerivE Γ :=
  Classical.choose (derivToNetS_surjective n)

theorem derivToNetS_netToDerivS {Γ : List Formula}
    (n : NetP Γ) : derivToNetS (netToDerivS n) = n :=
  Classical.choose_spec (derivToNetS_surjective n)

theorem netToDerivS_derivToNetS {Γ : List Formula}
    (x : DerivE Γ) : netToDerivS (derivToNetS x) = x :=
  derivToNetS_injective (derivToNetS_netToDerivS _)

/-- **S = C on the quotients**: the static G-net of the composite by cut elimination is the static
composite of the static G-nets. -/
theorem derivToNetS_derivCompE (hC : FuseClosed) (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    derivToNetS (derivCompE A x₂ x₁) = netCompP hC A (derivToNetS x₂) (derivToNetS x₁) := by
  induction x₂ using DerivE.ind with | h d₂ h₂ => ?_
  induction x₁ using DerivE.ind with | h d₁ h₁ => ?_
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  rw [derivCompE_mk d₂ h₂ d₁ h₁ hd hs, derivToNetS_mk, derivToNetS_mk, derivToNetS_mk, netCompP_mk]
  apply Quotient.sound
  show d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂
    ((GDeriv.gnetStatic d₂ h₂).cells.map toBlock)
    ((GDeriv.gnetStatic d₁ h₁).cells.map toBlock)))
  exact presentationEquivalent_trans (steps_cutForm_net d₂ h₂ d₁ h₁ hd hs) (fusionLaws.bridge _ _
    (fuseCut_congr (blocks_cells (presentationEquivalent_refl _))
      (blocks_cells (presentationEquivalent_refl _))))

/-- **The action commutes with the bijection**: an exchange word relocates the blocks
(`blocks_exchWord`). -/
theorem derivToNetS_derivActE (hA : ActClosed)
    {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (x : DerivE Γ) :
    derivToNetS (derivActE σ x) = netActP hA σ (derivToNetS x) := by
  induction x using DerivE.ind with | h d hd => ?_
  rw [derivActE_mk, derivToNetS_mk, derivToNetS_mk, netActP_mk]
  apply Quotient.sound
  show blockNet ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks |>.PresentationEquivalent
    (blockNet (((GDeriv.gnetStatic d hd).cells.map toBlock).map
      (Block.move (permAddr σ.pos))))
  rw [blocks_cast, blocks_exchWord, (wordOf_spec σ).2]
  exact fusionLaws.bridge _ _ (BlocksPresEquiv.map_move _ (blocks_cells
    (presentationEquivalent_refl _)))

theorem derivToNetS_derivIdentE (A : Formula) :
    derivToNetS (derivIdentE A) = netIdentP A :=
  rfl

/-- **The static correspondence, with the operations**: the cut-free G-derivations up to
`GDeriv.Equiv`, with composition by cut elimination (`derivCompE`), the action by exchange words
(`derivActE`) and the identity derivations (`derivIdentE`), and the G-nets up to presentation, with
static composition (`netCompP`), relocation (`netActP`) and the static identities (`netIdentP`),
are isomorphic on the same objects, by `[d] ↦ [d.net]`. Static: Theorem W, the laws of fusion and
S = C; nothing executes. -/
noncomputable def derivIsoS (hC : FuseClosed) (hA : ActClosed) :
    StarIsoUnits Formula.dual DerivE NetP derivActE (netActP hA) derivCompE (netCompP hC)
      derivIdentE netIdentP where
  toFun := derivToNetS
  invFun := netToDerivS
  left_inv := netToDerivS_derivToNetS
  right_inv := derivToNetS_netToDerivS
  map_act := fun σ a => derivToNetS_derivActE hA σ a
  map_comp := fun A _ _ _ _ g f => derivToNetS_derivCompE hC A g f
  map_ident := derivToNetS_derivIdentE

end CompDS

/-! ## The laws, transferred to `DerivE` -/

section Structure

/-- **The cut-free G-derivations up to `GDeriv.Equiv`, with composition by cut elimination
(`derivCompE`), satisfy Definition 7.2 with units**, transferred from `NetP` along the static
bijection (`derivIsoS`). Nothing executes. -/
theorem derivArrows_rightStarUnits (hC : FuseClosed) (hA : ActClosed) :
    RightStarPolycategoryUnits Formula.dual DerivE derivActE derivCompE derivIdentE where
  toRightStarPolycategory :=
    (netP_rightStarUnits hC hA).toRightStarPolycategory.of_surjective
      (derivIsoS hC hA).invFun (fun b => ⟨_, (derivIsoS hC hA).left_inv b⟩)
      (fun σ a => ((derivIsoS hC hA).inv_act σ a).symm)
      (fun A _ _ _ _ g f => ((derivIsoS hC hA).inv_comp A g f).symm)
  unit_left := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIsoS hC hA).invFun a = b :=
      ⟨_, (derivIsoS hC hA).left_inv b⟩
    have e := congrArg (derivIsoS hC hA).invFun
      ((netP_rightStarUnits hC hA).unit_left A a)
    rwa [(derivIsoS hC hA).inv_comp, (derivIsoS hC hA).inv_act,
      (derivIsoS hC hA).inv_ident] at e
  unit_right := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIsoS hC hA).invFun a = b :=
      ⟨_, (derivIsoS hC hA).left_inv b⟩
    have e := congrArg (derivIsoS hC hA).invFun
      ((netP_rightStarUnits hC hA).unit_right A a)
    rwa [(derivIsoS hC hA).inv_comp, (derivIsoS hC hA).inv_act,
      (derivIsoS hC hA).inv_ident] at e

end Structure

/-! ## Composition three ways, the static part -/

section ThreeWay

variable {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **Composition three ways, the static part**. For cut-free `d₂` and `d₁`: the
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
  ⟨GDeriv.exists_cutFree_steps _, fun _ _ hd hd' h h' => GDeriv.normalForm_equiv hd hd' h h',
    fun _ hd h => steps_cutForm_net d₂ h₂ d₁ h₁ hd h⟩

end ThreeWay

end TranscendentalSyntax.MLL.LocalisedStellar
