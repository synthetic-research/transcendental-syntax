import Experiments.LocalisedStellar.CompositionExecution

/-!
# The localised stellar model: agreement of static composition with execution

Composition of G-proofs is defined statically, twice: by cut elimination on derivations (S,
`derivCompE`, in `LocalisedStellar.GDerivationComposition`) and by fusion of blocks on G-nets (C,
`netCompP`, in `LocalisedStellar.GNetStaticComposition`). The executed composite (E) is their
interpretation in the stellar model, and the agreement of the three is a theorem. Nothing static is
defined through execution.

**The interpretation of derivations with cuts.**
- `GDeriv.exists_cutFree_interp`: every derivation has a cut-free derivation with the same
  interpretation and a presentation-equivalent static net. By induction: the `⅋`, `⊗` and exchange
  clauses of the interpretation and of the static net are compositional; at a cut, the cut-free
  derivations of the premises are cut and reduced (weak normalisation), the reduct's net presents
  the static fusion (`GDeriv.Steps.staticBlocks`), and the interpretation of the cut is the class
  of the executed composite (`homComp_cls`), which the static fusion presents (C = E for cut-free
  derivations, `fuseCut_blocks_plainSite_repComp`).
- `GDeriv.interp_eq_staticNet`: the interpretation of a derivation with cuts is the class of its
  static net, as `GDeriv.interp_eq_net` is for cut-free derivations.
- `GDeriv.CutRed.interp`, `GDeriv.Step.interp` and `GDeriv.Steps.interp`: reduction keeps the
  interpretation, from the preservation of the static net (`GDeriv.interp_eq_of_staticBlocks`). No
  stellar law is proved per rule.
- The interpretation of exchanges, of words of exchanges and of the cut-form
  (`GDeriv.interp_exchWord`, `GDeriv.interp_cutForm`: the cut-form is interpreted by Shulman's
  composite of the interpretations).

**The classes** (`interpD`): the interpretation of a class of cut-free derivations, well defined by
A2's static kernel.

**On the quotients: `NetP` is `NetE`**, statically (`netPToE`, `netEToP`). On G-nets, presentation
equivalence of the stars is `~E` (`GNet.presentationEquivalent_iff_erasedEquivalent`), since `~E` is
`~ps` and `~ps` forgets only the sites of plain rays, of which a G-net has none. Through this
identification:
- **`netCompE` is the operational counterpart of `netCompP`** (`netCompP_eq_netCompE`, C = E): the
  executed composition of G-nets up to `~E` is the static composition up to presentation;
- `netActE` is that of `netActP` (`netActP_eq_netActE`), and `netIdentE` that of `netIdentP`
  (`netIdentP_eq_netIdentE`, static);
- so the identity on G-nets is an isomorphism of `∗`-polycategories with units from `NetP` onto
  `NetE` (`netIsoPE`): `NetE` and `NetP` are the same G-nets, with provably equal equalities.

**Composition three ways** (`composition_execution`, with `hMGU`): the static fusion of the
operands' nets is `~ps` their executed composite (C = E), and the interpretation of every cut-free
reduct of the cut-form is Shulman's composite of the interpretations (S = E). On the classes, the
interpretation of `derivCompE` is the composite of the interpretations (`interpD_derivCompE`, in
Shulman's hom-set up to `~ps`; `interpE_derivCompE`, up to `~E`). The static part is
`composition_static`.

**The stellar reading of the static isomorphism** (`derivHomIsoS`): the static isomorphism from
`DerivE` onto `NetP` (`derivIsoS`), the identification of `NetP` with `NetE` (`netIsoPE`) and the
representation theorem (`gnetIso`), composed (`StarIsoUnits.trans`), an isomorphism of
`∗`-polycategories with units from `DerivE`, with composition by cut elimination, onto the
sign-tested arrows up to `~E`, whose map is the interpretation (`derivHomIsoS_toFun`).

**`hMGU`** enters only where something executes (`repComp`, `GNet.comp`, `GDeriv.interp`,
`netCompE`), always as the first explicit argument. Closure stays a parameter (`hC : FuseClosed`,
`hA : ActClosed`) of the statements about `netCompP` and `netActP`.

**Outside sources of C = E**: as in `LocalisedStellar.CompositionExecution`, `GShape`'s decoding of
cells, and the main library's MLL+MIX sequentialisation through the interpretation (`leftGNet`,
`rightGNet`). The static legs (S, C and S = C) do not use the interpretation; C decodes cells
through `GShape` too (`GNet.cells`, in `GNet.fuseBlocks`).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CompositionExecution`, through its definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryCompositionThreeWay.lean` (the interpretation of derivations with cuts, and the
quotients) and `Probe/PolycategoryCorrespondence.lean` (the interpretation of exchanges and of the
cut-form, and `interpD`), of branch `research/c3-v0-multiplicative` at a415129, unchanged but for
these:
- the names: `sblocks` and `snet` are `staticBlocks` and `staticNet`, `sameErased` is
  `erasedEquivalent`, and `compP`, `actP`, `identP`, `compN`, `actN` and `identN` are `netCompP`,
  `netActP`, `netIdentP`, `netCompE`, `netActE` and `netIdentE`, in every name made from them
  (`GDeriv.interp_eq_staticNet`, `GDeriv.interp_eq_of_staticBlocks`,
  `GNet.presentationEquivalent_iff_erasedEquivalent`, `netCompP_eq_netCompE`, `netActP_eq_netActE`,
  `netIdentP_eq_netIdentE`); and `main`'s names of the lemmas used;
- the hypotheses: Theorem W is dropped from `netIdentP_eq_netIdentE`, `netCompP_eq_netCompE`,
  `netActP_eq_netActE` and `netIsoPE`; the last three are stated with `netCompP hC` and
  `netActP hA`, where the probe had its wrappers `compPW hW` and `actPW hW` (whose closure proof is
  Theorem W's); the proofs use the discharged forms where the probe used its primed ones;
- `main`'s forms: the hom-sets (`Hom`, `homAct`, `homComp`, `homAct_refl`) take `hMGU` as their
  first explicit argument;
- new: `composition_execution`, restated without `compD` (the second conjunct is the composite of
  the interpretations, where the probe had `compD`'s class), `interpD_derivCompE`,
  `interpE_derivCompE`, `derivHomIsoS` and `derivHomIsoS_toFun`;
- not ported: the probe's records (`compDS_eq_compD`, `netPToE_derivToNetS`, its form of
  `composition_execution`) and `netPToE_mk`, which nothing uses;
- elsewhere: the probe's `GNet.stars_not_plain` is in `LocalisedStellar.CompositionExecution`, with
  its name, where the copy `GNet.noPlain'` of `Probe/PolycategoryFusionExecution.lean` is not
  ported;
- docstrings no longer cite the design's sections or research packages; the lines over 100
  characters are rewrapped; the header is new.

**Scope.** G-nets and cut-free G-derivations at root placements; the calculus G with cut. Equality
kinds: presentation equivalence, `~ps` and `~E` (`PlainSiteEquivalent`, `ErasedEquivalent`),
`GDeriv.Equiv`, and equality in the quotients (`DerivE`, `NetP`, `NetE`) and in Shulman's hom-sets.
Counting classes, on the library's ray-injective execution, #292's linear base and stable sites;
not ES2022 as printed; MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar CompositionExecution

/-! ## The interpretation of exchanges, cuts and the cut-form -/

section Interpretation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem GDeriv.interp_exch {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ₀ ++ A :: B :: Δ)) :
    (GDeriv.exch Γ₀ d).interp hMGU = homAct hMGU _ (exchIso Γ₀ A B Δ) (d.interp hMGU) := rfl

theorem GDeriv.interp_cut {A : Formula} {Γ Δ : List Formula} (d : GDeriv (A :: Γ))
    (d' : GDeriv (A.dual :: Δ)) :
    (GDeriv.cut d d').interp hMGU = cutHom hMGU (d.interp hMGU) (d'.interp hMGU) := rfl

/-- **A derivation read over an equal list is interpreted by the identity permutation.** -/
theorem GDeriv.interp_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).interp hMGU = homAct hMGU _ (ListIso.ofEq h) (d.interp hMGU) := by
  subst h
  exact (homAct_refl hMGU _).symm

theorem GDeriv.interp_exchAt (i : Nat) {L : List Formula} (d : GDeriv L) :
    (d.exchAt i).interp hMGU = homAct hMGU _ (swapIso i L) (d.interp hMGU) := by
  by_cases h : i + 1 < L.length
  · simp only [GDeriv.exchAt, swapIso, dite_eq_left h]
    rw [GDeriv.interp_cast, GDeriv.interp_exch, GDeriv.interp_cast, homAct_trans, homAct_trans]
  · simp only [GDeriv.exchAt, swapIso, dite_eq_right h]
    exact GDeriv.interp_cast hMGU _ d

/-- **A word of exchanges is interpreted by the action of its permutation.** -/
theorem GDeriv.interp_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} (d : GDeriv L),
    (d.exchWord V).interp hMGU = homAct hMGU _ (wordIso V L) (d.interp hMGU)
  | [], _, _ => (homAct_refl hMGU _).symm
  | i :: V, _, d => by
      show ((d.exchWord V).exchAt i).interp hMGU =
        homAct hMGU _ ((wordIso V _).trans (swapIso i _)) (d.interp hMGU)
      rw [GDeriv.interp_exchAt, GDeriv.interp_exchWord V d, homAct_trans]

/-- **Bringing a formula to the front is interpreted by the front permutation**: `interp`'s
`exch` clause, word by word. -/
theorem GDeriv.interp_front {Δ₁ Δ₂ : List Formula} {A : Formula} (d : GDeriv (Δ₁ ++ A :: Δ₂)) :
    ((d.exchWord (List.range' 0 Δ₁.length)).cast (Coxeter.swapWord_front Δ₁ A Δ₂)).interp hMGU =
      homAct hMGU _ (frontIso Δ₁ A Δ₂) (d.interp hMGU) := by
  rw [GDeriv.interp_cast, GDeriv.interp_exchWord, ← homAct_trans]
  rfl

/-- **The interpretation of the cut-form is Shulman's composite of the interpretations**, for all
derivations: `interp`'s `cut` and `exch` clauses, and equivariance (2.7), whose induced
permutation is the identity (`cutSum_frontIso`). -/
theorem GDeriv.interp_cutForm (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) :
    (cutForm A d₂ d₁).interp hMGU =
      homComp hMGU (isSignTestedArrow_closed hMGU) A (d₂.interp hMGU) (d₁.interp hMGU) := by
  have e := (signTestedArrows_rightStar hMGU).equivariance A (frontIso Δ₁ A Δ₂)
    (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂)
    (d₁.interp hMGU) (d₂.interp hMGU)
  have hid : ((ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂)
      (frontIso_cut Ψ₁ A.dual Ψ₂)).trans
        (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))).trans
      (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm) = ListIso.refl _ :=
    ListIso.ext (by rw [ListIso.pos_trans_ofEq, ListIso.pos_trans_ofEq, cutSum_frontIso]; rfl)
  calc (cutForm A d₂ d₁).interp hMGU
      = homAct hMGU _ (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm)
          (homAct hMGU _ (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))
            (homComp hMGU _ A (homAct hMGU _ (frontIso Ψ₁ A.dual Ψ₂) (d₂.interp hMGU))
              (homAct hMGU _ (frontIso Δ₁ A Δ₂) (d₁.interp hMGU)))) := by
        rw [cutForm, GDeriv.interp_cast, GDeriv.interp_cut, GDeriv.interp_front,
          GDeriv.interp_front]
        rfl
    _ = homAct hMGU _ (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm)
          (homAct hMGU _ (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))
            (homAct hMGU _ (ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂)
              (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂))
              (homComp hMGU _ A (d₂.interp hMGU) (d₁.interp hMGU)))) :=
        congrArg (fun x => homAct hMGU _ _ (homAct hMGU _ _ x)) e
    _ = homAct hMGU _ (((ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂)
          (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂)).trans
            (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))).trans
          (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm))
          (homComp hMGU _ A (d₂.interp hMGU) (d₁.interp hMGU)) := by
        rw [homAct_trans, homAct_trans]
    _ = homComp hMGU _ A (d₂.interp hMGU) (d₁.interp hMGU) := by
        rw [hid, homAct_refl]

/-! ## The interpretation of derivations with cuts -/

/-- **Every derivation has a cut-free derivation with the same interpretation and a
presentation-equivalent static net.** By induction: the `⅋`, `⊗` and exchange clauses of the
interpretation and of the static net are compositional; at a cut, the cut-free derivations of the
premises are cut against each other and reduced (weak normalisation), the reduct's net presents the
static fusion (`Steps.staticBlocks`), and the interpretation of the cut is the class of the executed
composite (`homComp_cls`), which the static fusion presents (C = E). -/
theorem GDeriv.exists_cutFree_interp : ∀ {Γ : List Formula} (D : GDeriv Γ),
    ∃ e : GDeriv Γ, e.CutFree ∧ BlocksPresEquiv D.staticBlocks e.blocks ∧
      D.interp hMGU = e.interp hMGU
  | _, .ax e h => ⟨.ax e h, trivial, fusionLaws.presEquiv_refl _, rfl⟩
  | _, .par D => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      refine ⟨.par e, he, BlocksPresEquiv.map_move parAddr hb, ?_⟩
      show parHom hMGU (D.interp hMGU) = parHom hMGU (e.interp hMGU)
      rw [hi]
  | _, .tensor D D' => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      obtain ⟨e', he', hb', hi'⟩ := GDeriv.exists_cutFree_interp D'
      refine ⟨.tensor e e', ⟨he, he'⟩, BlocksPresEquiv.append (BlocksPresEquiv.map_move _ hb)
        (BlocksPresEquiv.map_move _ hb'), ?_⟩
      show tensorHom hMGU (D.interp hMGU) (D'.interp hMGU) =
        tensorHom hMGU (e.interp hMGU) (e'.interp hMGU)
      rw [hi, hi']
  | _, .exch Γ D => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      refine ⟨.exch Γ e, he, BlocksPresEquiv.map_move _ hb, ?_⟩
      show homAct hMGU _ (exchIso Γ _ _ _) (D.interp hMGU)
        = homAct hMGU _ (exchIso Γ _ _ _) (e.interp hMGU)
      rw [hi]
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) D D' => by
      obtain ⟨e, he, hb, hi⟩ := GDeriv.exists_cutFree_interp D
      obtain ⟨e', he', hb', hi'⟩ := GDeriv.exists_cutFree_interp D'
      obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (GDeriv.cut e e')
      have hsd : BlocksPresEquiv (fuseCut A [] Δ [] Γ e'.blocks e.blocks) d.blocks := by
        have h := hs.staticBlocks
        rwa [GDeriv.staticBlocks_cut, GDeriv.staticBlocks_eq_blocks e he,
          GDeriv.staticBlocks_eq_blocks e' he',
          GDeriv.staticBlocks_eq_blocks d hd] at h
      have hcut : BlocksPresEquiv (fuseCut A [] Δ [] Γ D'.staticBlocks D.staticBlocks) d.blocks :=
        fusionLaws.presEquiv_trans _ _ _ (GNetStaticComposition.fuseCut_congr hb' hb) hsd
      refine ⟨d, hd, hcut, ?_⟩
      obtain ⟨k, ek⟩ := e.interp_eq_net hMGU he
      obtain ⟨k', ek'⟩ := e'.interp_eq_net hMGU he'
      obtain ⟨kd, ed⟩ := d.interp_eq_net hMGU hd
      show cutHom hMGU (D.interp hMGU) (D'.interp hMGU) = d.interp hMGU
      rw [hi, hi', ← ek, ← ek', ← ed]
      unfold cutHom
      rw [homComp_cls, homAct_ofEq]
      apply (isSignTestedArrow_closed hMGU).laws.cls_eq
      exact (fuseCut_blocks_plainSite_repComp hMGU (A := A) (Ψ₁ := []) (Ψ₂ := Δ) (Δ₁ := [])
        (Δ₂ := Γ) e' he' e he).symm.trans
        (PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ hsd))

/-- **The interpretation of a derivation with cuts is the class of its static net**,
an equality in Shulman's hom-set, so up to `~ps`, as `GDeriv.interp_eq_net` for cut-free
derivations. -/
theorem GDeriv.interp_eq_staticNet {Γ : List Formula} (D : GDeriv Γ) :
    ∃ h : IsSignTestedArrow (rootPlacement Γ 0) D.staticNet,
      (isSignTestedArrow_closed hMGU).laws.cls h = D.interp hMGU := by
  obtain ⟨e, he, hb, hi⟩ := D.exists_cutFree_interp hMGU
  obtain ⟨h, eh⟩ := e.interp_eq_net hMGU he
  have hps : PlainSiteEquivalent e.net D.staticNet :=
    PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ (fusionLaws.presEquiv_symm _ _ hb))
  exact ⟨(isSignTestedArrow_closed hMGU).congr hps h,
    ((isSignTestedArrow_closed hMGU).laws.cls_eq _ _ hps.symm).trans (eh.trans hi.symm)⟩

/-- **Derivations with presentation-equivalent static nets have one interpretation**:
`interp_eq_staticNet` twice and `cls_eq`. -/
theorem GDeriv.interp_eq_of_staticBlocks {Γ : List Formula} {D D' : GDeriv Γ}
    (h : BlocksPresEquiv D.staticBlocks D'.staticBlocks) : D.interp hMGU = D'.interp hMGU := by
  obtain ⟨k, ek⟩ := D.interp_eq_staticNet hMGU
  obtain ⟨k', ek'⟩ := D'.interp_eq_staticNet hMGU
  rw [← ek, ← ek']
  exact (isSignTestedArrow_closed hMGU).laws.cls_eq _ _
    (PlainSiteEquivalent.of_equivalent (fusionLaws.bridge _ _ h))

/-- **A rule keeps the interpretation**: the static net is kept, and
`interp_eq_staticNet`. No stellar law is proved per rule. -/
theorem GDeriv.CutRed.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.CutRed D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_staticBlocks hMGU h.staticBlocks

/-- **One step keeps the interpretation, in any context**. -/
theorem GDeriv.Step.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_staticBlocks hMGU h.staticBlocks

/-- **Reduction sequences keep the interpretation**. -/
theorem GDeriv.Steps.interp {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    D.interp hMGU = D'.interp hMGU :=
  GDeriv.interp_eq_of_staticBlocks hMGU h.staticBlocks

end Interpretation

/-! ## The interpretation of the classes -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The interpretation of a class**, on the nose (`~ps`): well defined by A2's kernel in its
static form, since equivalent derivations have nets equal up to presentation. -/
noncomputable def interpD {Γ : List Formula} : DerivE Γ
    → Hom hMGU (isSignTestedArrow_closed hMGU) Γ :=
  Quotient.lift (fun d => d.1.interp hMGU) fun d d' e => by
    obtain ⟨h, eh⟩ := d.1.interp_eq_net hMGU d.2
    obtain ⟨h', eh'⟩ := d'.1.interp_eq_net hMGU d'.2
    rw [← eh, ← eh']
    exact (isSignTestedArrow_closed hMGU).laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent
      ((GDeriv.net_presentationEquivalent_iff _ _ d.2 d'.2).2 e))

theorem interpD_mk {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    interpD hMGU (DerivE.mk d hd) = d.interp hMGU := rfl

end Classes

/-! ## On the quotients: `NetP` is `NetE` -/

section Quotients

/-- **Forgetting the sites of plain rays leaves a G-net unchanged** (`forgetSite_of_not_plain`). -/
theorem GNet.mapRays_forgetSite {Θ : Placement} (N : GNet Θ) :
    N.stars.mapRays forgetSite = N.stars :=
  TranscendentalSyntax.MLL.mapRays_eq_self fun r =>
    forgetSite_of_not_plain (N.stars_not_plain r.rayRef_eq)

/-- **On G-nets, presentation equivalence of the stars is `~E`**, statically: `~E` is `~ps`
(`GNet.erasedEquivalent_iff`), and `~ps` forgets only the sites of plain rays, of which a G-net has
none. -/
theorem GNet.presentationEquivalent_iff_erasedEquivalent {Θ : Placement} (N N' : GNet Θ) :
    N.stars.PresentationEquivalent N'.stars ↔ ErasedEquivalent N.stars N'.stars := by
  rw [GNet.erasedEquivalent_iff]
  show _ ↔ (N.stars.mapRays forgetSite).PresentationEquivalent
    (N'.stars.mapRays forgetSite)
  rw [N.mapRays_forgetSite, N'.mapRays_forgetSite]

/-- **`NetP` is `NetE`**, statically: the identity on G-nets, between the two quotients. -/
def netPToE {Γ : List Formula} : NetP Γ → NetE Γ :=
  Quotient.lift (fun N => Quotient.mk (gnetSetoid Γ) N)
    fun _ _ h => Quotient.sound ((GNet.presentationEquivalent_iff_erasedEquivalent _ _).1 h)

/-- **Its inverse**, the identity on G-nets the other way. -/
def netEToP {Γ : List Formula} : NetE Γ → NetP Γ :=
  Quotient.lift (fun N => NetP.mk N)
    fun _ _ h => Quotient.sound ((GNet.presentationEquivalent_iff_erasedEquivalent _ _).2 h)

theorem netEToP_netPToE {Γ : List Formula} (x : NetP Γ) : netEToP (netPToE x) = x :=
  NetP.ind (fun _ => rfl) x

theorem netPToE_netEToP {Γ : List Formula} (y : NetE Γ) : netPToE (netEToP y) = y :=
  Quotient.ind (motive := fun y => netPToE (netEToP y) = y) (fun _ => rfl) y

/-- **The static identities are the executed ones**, statically: both are the canonical identity
up to `~E` (`net_identDeriv`, `GNet.ident_erasedEquivalent`). -/
theorem netIdentP_eq_netIdentE (A : Formula) :
    netPToE (netIdentP A) = netIdentE A := by
  apply Quotient.sound
  show ErasedEquivalent (identDeriv A).net (GNet.ident A).stars
  rw [net_identDeriv]
  exact (GNet.ident_erasedEquivalent A).symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **C = E on the quotients**: through the identification, static composition is the executed
composition. -/
theorem netCompP_eq_netCompE (hC : FuseClosed) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (x₂ : NetP (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : NetP (Δ₁ ++ A :: Δ₂)) :
    netPToE (netCompP hC A x₂ x₁) = netCompE hMGU A (netPToE x₂) (netPToE x₁) := by
  induction x₂ using NetP.ind with | h N₂ => ?_
  induction x₁ using NetP.ind with | h N₁ => ?_
  apply Quotient.sound
  show ErasedEquivalent (blockNet (GNet.fuseBlocks N₂ N₁)) (GNet.ofSignTested _ _).stars
  exact (ErasedEquivalent.of_equivalent (fuseCut_presents_repComp hMGU N₂ N₁)).trans
    (GNet.ofSignTested_erasedEquivalent _ _).symm

/-- **The static action is the executed one**: relocating the blocks of the cells is naming the
stars (`named_blockNet`), up to `~E`. -/
theorem netActP_eq_netActE (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (x : NetP Γ) : netPToE (netActP hA σ x) = netActE hMGU σ (netPToE x) := by
  induction x using NetP.ind with | h N => ?_
  apply Quotient.sound
  show ErasedEquivalent (blockNet (GNet.actBlocks σ N)) (GNet.ofSignTested _ _).stars
  refine ErasedEquivalent.trans ?_ (GNet.ofSignTested_erasedEquivalent _ _).symm
  have hbs := CompositionExecution.blocks_lt_of_gnet
    (N := N.ofPresentationEquivalent (GNetStaticComposition.cells_presents N)) rfl
  unfold GNet.actBlocks
  rw [← CompositionExecution.named_blockNet σ.fst σ.nodup hbs]
  exact erasedEquivalent_named (ErasedEquivalent.of_equivalent
    (GNetStaticComposition.cells_presents N)).symm

/-- **The static `∗`-polycategory is the executed one**: the identity on G-nets is an isomorphism
of `NetP`, with static composition, relocation and identities, onto `NetE`, with the wired cut,
naming and `GNet.ident`. -/
noncomputable def netIsoPE (hC : FuseClosed) (hA : ActClosed) :
    StarIsoUnits Formula.dual NetP NetE (netActP hA) (netActE hMGU) (netCompP hC) (netCompE hMGU)
      netIdentP netIdentE where
  toFun := netPToE
  invFun := netEToP
  left_inv := netEToP_netPToE
  right_inv := netPToE_netEToP
  map_act := fun σ a => netActP_eq_netActE hMGU hA σ a
  map_comp := fun A _ _ _ _ g f => netCompP_eq_netCompE hMGU hC A g f
  map_ident := netIdentP_eq_netIdentE

end Quotients

/-! ## Composition three ways, with `hMGU`, and S = E without `compD` -/

section Agreement

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **Composition three ways, with `hMGU`.** The static fusion of the operands' nets is `~ps` their
executed composite (C = E); and the interpretation of every cut-free reduct of the cut-form is
Shulman's composite of the operands' interpretations (S = E). S = E follows from S = C and C = E:
the net of the reduct presents the static fusion, which is `~ps` the executed composite, whose class
is the composite of the interpretations (`homComp_cls`). -/
theorem composition_execution (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    PlainSiteEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks))
        (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net) ∧
      ∀ (d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)), d.CutFree → GDeriv.Steps (cutForm A d₂ d₁) d →
        d.interp hMGU =
          homComp hMGU (isSignTestedArrow_closed hMGU) A (d₂.interp hMGU) (d₁.interp hMGU) := by
  refine ⟨fuseCut_blocks_plainSite_repComp hMGU d₂ h₂ d₁ h₁, fun d hd h => ?_⟩
  obtain ⟨k, ek⟩ := d.interp_eq_net hMGU hd
  obtain ⟨k₂, ek₂⟩ := d₂.interp_eq_net hMGU h₂
  obtain ⟨k₁, ek₁⟩ := d₁.interp_eq_net hMGU h₁
  rw [← ek, ← ek₂, ← ek₁, homComp_cls]
  apply (isSignTestedArrow_closed hMGU).laws.cls_eq
  exact (PlainSiteEquivalent.of_equivalent (steps_cutForm_net d₂ h₂ d₁ h₁ hd h)).trans
    (fuseCut_blocks_plainSite_repComp hMGU d₂ h₂ d₁ h₁)

/-- **S = E on the classes**: the interpretation of the composite by cut elimination is Shulman's
composite of the interpretations, an equality in the hom-set (`~ps`). Reduction keeps the
interpretation (`GDeriv.Steps.interp`), and the interpretation of the cut-form is the composite
(`GDeriv.interp_cutForm`). -/
theorem interpD_derivCompE (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    interpD hMGU (derivCompE A x₂ x₁) =
      homComp hMGU (isSignTestedArrow_closed hMGU) A (interpD hMGU x₂) (interpD hMGU x₁) := by
  induction x₂ using DerivE.ind with | h d₂ h₂ => ?_
  induction x₁ using DerivE.ind with | h d₁ h₁ => ?_
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  rw [derivCompE_mk d₂ h₂ d₁ h₁ hd hs, interpD_mk, interpD_mk, interpD_mk, ← hs.interp hMGU,
    GDeriv.interp_cutForm]

/-- **S = E on the classes, up to `~E`** (`HomE`). -/
theorem interpE_derivCompE (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    clsE hMGU (interpD hMGU (derivCompE A x₂ x₁)) =
      homCompE hMGU A (clsE hMGU (interpD hMGU x₂)) (clsE hMGU (interpD hMGU x₁)) := by
  rw [interpD_derivCompE]
  rfl

/-- **The stellar reading of the static isomorphism**: the cut-free G-derivations up to
`GDeriv.Equiv`, with composition by cut elimination, the action by exchange words and the identity
derivations, are isomorphic to the sign-tested arrows up to `~E`, as `∗`-polycategories with units:
the static isomorphism onto `NetP` (`derivIsoS`), the static identification of `NetP` with `NetE`
(`netIsoPE`), and the representation theorem (`gnetIso`), composed (`StarIsoUnits.trans`). -/
noncomputable def derivHomIsoS (hC : FuseClosed) (hA : ActClosed) :
    StarIsoUnits Formula.dual DerivE (HomE hMGU) derivActE (homActE hMGU) derivCompE
      (homCompE hMGU) derivIdentE (homIdentE hMGU) :=
  (derivIsoS hC hA).trans ((netIsoPE hMGU hC hA).trans (gnetIso hMGU))

/-- **Its map is the interpretation**, up to `~E`. -/
theorem derivHomIsoS_toFun (hC : FuseClosed) (hA : ActClosed) {Γ : List Formula} (x : DerivE Γ) :
    (derivHomIsoS hMGU hC hA).toFun x = clsE hMGU (interpD hMGU x) := by
  induction x using DerivE.ind with | h d hd => ?_
  obtain ⟨k, ek⟩ := d.interp_eq_net hMGU hd
  show clsE hMGU ((isSignTestedArrow_closed hMGU).laws.cls (GNet.over (d.gnetStatic hd))) =
    clsE hMGU (d.interp hMGU)
  rw [← ek]
  apply congrArg (clsE hMGU)
  apply (isSignTestedArrow_closed hMGU).laws.cls_eq
  rw [GDeriv.gnetStatic_stars]
  exact PlainSiteEquivalent.refl _

end Agreement

end TranscendentalSyntax.MLL.LocalisedStellar
