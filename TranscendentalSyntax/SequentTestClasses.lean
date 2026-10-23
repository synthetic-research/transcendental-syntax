import TranscendentalSyntax.ProofStructureTestClasses
import TranscendentalSyntax.ProofStructureTestExistence

/-!
# Lemma 5.2 and Lemma 5.12 for the sequent's test, counting classes

ES2022's Prop 5.9 applies Lemma 5.2 in two instances. In instance (ii) a structure's test
`Φ_S^{test(ϕ)}` faces the vehicle `Ψ = +t.Φ^ax_S`; in instance (i) the sequent's test beside
the adapters, `T = Test(⊢ Γ)^ϕ ⊎ Φ_adapters` (Defs 5.4 and 5.6), faces the same vehicle.
Counting classes, as the thesis's §69.4 reads `⊥`, #224 proved instance (ii) as an identity of
executions and compared instance (i) with instance (ii) beside the vehicle. Instance (i) as an
identity of its own needed the renamed test's acyclicity. This module proves it, and states
#224's results with nothing assumed constructed (#135, the follow-ups to #224's review).

- **Acyclicity along a correspondence of links** (general,
  `DependencyAcyclic.of_linkCorrespondence`). Constellations that correspond link for link
  (#205) have the same links between the same stars, at the same ray positions. So a closed
  non-backtracking walk in one is one in the other (`DependencyWalk.across`).
- **The renamed test is acyclic** (`ProofStructure.renamedTest_dependencyAcyclic`). #221's
  acyclicity of the test for `{±c}` passes, in three correspondences of links:
  - to the test for all colours, which give the same links inside it (#198);
  - along #217's recolouring up to the renaming of roots;
  - back to `{±c}` inside the renamed test (#217).
- **Lemma 5.2's instance (i), counting classes**
  (`ProofStructure.sequentTest_vehicle_executionRaw_presentationEquivalent`). Take a cut-free
  well-typed structure whose conclusions are labelled by `Γ`, a switching `ϕ` of `ST(⊢ Γ)` and
  `T` as above. Then `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are equivalent presentations,
  multiplicities included, `Ex` executing for `{±c} ∪ {±t}`.
  - For the renamed test, it is #220's union theorem, applied as #224 applies it to the
    structure's test (`ProofStructure.renamedTest_vehicle_executionRaw_presentationEquivalent`).
    The union's hypotheses come from #217's `renamedTest_*` lemmas, the test's bounded support
    (#203), the acyclicity above, and the vehicle having no `c`-ray (#198).
  - #217's equivalence of presentations between the renamed test and `T` carries it to `T`.
  - So `T ⊥ Ψ` exactly when `Ex(T) ⊥ Ψ`, either way round, for `⊥^fin` and `⊥^1` counting
    classes (`ProofStructure.sequentTest_vehicle_orthogonalFinClasses_iff`, and the like).
  - And the behaviour `{Ψ}^⊥` contains `T` exactly when it contains `Ex(T)`: Lemma 5.12
    counting classes (`ProofStructure.sequentTest_lemma5_12_orthogonalFinClasses`,
    `ProofStructure.sequentTest_lemma5_12_orthogonalOneClasses`), by #218's behaviours.
- **With nothing assumed constructed** (`…_of_wellTyped`). For a well-formed, well-typed,
  cut-free structure, the test, the adapters and the vehicle are constructed (#222). So #224's
  results and the ones above hold with these constellations quantified existentially, as #222
  states #217's. Instance (ii) asks only for the typing, not for `Γ`.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. ES2022's Lemma
5.2 and Lemma 5.12 are read counting classes, as the thesis's §69.4 and Lemma 69.8 read them.
They are proved for Prop 5.9's instance (i): cut-free well-formed structures, well typed with
their conclusions labelled by `Γ`, with #216's reading of Def 5.4 (`SequentTests`: only the
axiom bullet's star is removed, and every conclusion star is kept). Instance (i)'s identity is
stated for `T` itself, with no renaming; the renamed test appears only in its proof. The
renaming of roots enters a statement only where `T` is compared with the structure's test:
their classes correspond one to one (#224), while their entries correspond up to the renaming
(#217). Not here: `⊥^R`; structures with cuts; and Prop 5.9 itself, whose other half is Cor
4.32 (§4.3's Thm 4.31), not formalised.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Acyclicity along a correspondence of links -/

section Correspondence

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- A traversal of a link, across a link-for-link correspondence: the link between the rays at
the same positions, traversed the same way. -/
def DependencyDart.across (h : R.LinkCorrespondence R' S S') (t : DependencyDart R S) :
    DependencyDart R' S' :=
  ⟨t.link.across h, t.reverse⟩

/-- **A non-backtracking walk, across, is one**, through the same stars by the same ray
positions. -/
theorem DependencyWalk.across (h : R.LinkCorrespondence R' S S') {t l : DependencyDart R S}
    (w : DependencyWalk t l) : DependencyWalk (t.across h) (l.across h) := by
  induction w with
  | single => exact .single _
  | @cons t u _ chain forward _ ih =>
      exact DependencyWalk.cons (t := t.across h) (u := u.across h) chain forward ih

/-- **Acyclicity is reflected by a link-for-link correspondence**: a closed non-backtracking
walk in `R` is one in `R'`. -/
theorem DependencyAcyclic.of_linkCorrespondence (h : R.LinkCorrespondence R' S S')
    (hacyc : DependencyAcyclic R' S') : DependencyAcyclic R S :=
  fun _ _ w => hacyc _ _ (w.across h)

/-- **So constellations that correspond link for link are acyclic together.** -/
theorem DependencyAcyclic.linkCorrespondence_iff (h : R.LinkCorrespondence R' S S') :
    DependencyAcyclic R S ↔ DependencyAcyclic R' S' :=
  ⟨DependencyAcyclic.of_linkCorrespondence h.symm, DependencyAcyclic.of_linkCorrespondence h⟩

end Correspondence

/-- **Mapping the rays keeps the support.** -/
theorem RawConstellation.SupportBelow.mapRays {Φ : RawConstellation σ} {N : Nat}
    (h : Φ.SupportBelow N) (f : Term σ → Term σ) : (Φ.mapRays f).SupportBelow N := by
  intro i hi
  apply h i
  unfold RawConstellation.mapRays at hi
  cases hΦi : Φ i with
  | none => rw [hΦi] at hi; cases hi
  | some _ => rfl

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat} {p : ProofStructure n}

namespace ProofStructure

/-! ## The renamed test is acyclic -/

/-- **The renamed test is acyclic for `{±c}`**: #221's acyclicity of the test, carried along
three correspondences of links. Inside the test, `{±c}` and all colours give the same links
(#198); the renamed test is a recolouring of the test up to the renaming of roots, for all
colours (#217); and inside the renamed test, all colours and `{±c}` give the same links
(#217). -/
theorem renamedTest_dependencyAcyclic (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {R : RawConstellation signature} (hR : p.test? choices = some R) :
    DependencyAcyclic (R.mapRays (testRename (testRenaming hwf hcf))) selectC :=
  DependencyAcyclic.of_linkCorrespondence
    (RawConstellation.SameLinks.recolouring
      (RawConstellation.SameLinks.symm (renamedTest_sameLinks hwf hcf hty hR))).toLinkCorrespondence
    (DependencyAcyclic.of_linkCorrespondence
      (RawConstellation.LinkCorrespondence.symm
        (test?_recolouringUpTo hwf hcf hty hR).toLinkCorrespondence)
      (DependencyAcyclic.of_linkCorrespondence
        (RawConstellation.SameLinks.recolouring (test?_sameLinks hR)).toLinkCorrespondence
        (test?_dependencyAcyclic hwf hcf hR)))

/-- **So every component of the renamed test is a tree** (#207's `TreeComponent`). -/
theorem renamedTest_treeComponent (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {choices : List Bool}
    {R : RawConstellation signature} (hR : p.test? choices = some R) (N o : Nat) :
    (R.mapRays (testRename (testRenaming hwf hcf))).TreeComponent selectC N o :=
  (renamedTest_dependencyAcyclic hwf hcf hty hR).treeComponent N o

/-! ## Lemma 5.2's instance (i), counting classes -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for the renamed test against the vehicle, counting classes**:
`Ex(Ex(R̃) ⊎ Ψ)` and `Ex(R̃ ⊎ Ψ)` are equivalent presentations, multiplicities included. It is
#220's union theorem, as for the structure's test (#224): the renamed test is objective,
renaming-linked, with unique partners and H1′ (#217), its support is the test's (#203), and its
components are trees; the vehicle has no `c`-ray (#198). -/
theorem renamedTest_vehicle_executionRaw_presentationEquivalent (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU (R.mapRays (testRename (testRenaming hwf hcf)))
          selectCT).disjointUnion V) selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU
        ((R.mapRays (testRename (testRenaming hwf hcf))).disjointUnion V) selectCT) := by
  have h' : V.NoSelectedRay selectC := testVehicle?_noSelectedRay hV
  obtain ⟨N, hN⟩ := test?_supportBelow hR
  obtain ⟨M, hM⟩ := vehicleWith?_supportBelow hV
  have h220 := rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees hMGU
    (renamedTest_objective hwf hcf hty hR) (vehicleWith?_objective hV) selectT_opClosed
    selectC_opClosed (fun b f ht hc => selectC_selectT_disjoint b f hc ht)
    (renamedTest_renamesSelected hwf hcf hty hR) h'
    (RawConstellation.SupportBelow.disjointUnion (RawConstellation.SupportBelow.mapRays hN _) hM)
    (RawConstellation.UniquePartners.disjointUnion (renamedTest_uniquePartners hwf hcf hty hR) h')
    (RawConstellation.RenamingLinked.disjointUnion (renamedTest_renamingLinked hwf hcf hty hR) h')
    (fun o => (DependencyAcyclic.disjointUnion (renamedTest_dependencyAcyclic hwf hcf hty hR)
      h').treeComponent _ o.val)
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  rw [hswap] at h220
  obtain ⟨e₁⟩ := h220
  obtain ⟨e₀⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT)
    ((rayInjectiveExecutionRaw_reselect hMGU (renamedTest_sameLinks hwf hcf hty hR)).disjointUnion
      (RawConstellation.PresentationEquiv.refl V))
  exact ⟨e₀.trans e₁⟩

/-- **Lemma 5.2's instance (i), counting classes**: for a cut-free well-typed structure whose
conclusions are labelled by `Γ`, a switching `ϕ` of `ST(⊢ Γ)`, the adapters `Φ` and the vehicle
`Ψ = +t.Φ^ax_S`, with `T = Test(⊢ Γ)^ϕ ⊎ Φ`, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are equivalent
presentations, multiplicities included. `T` presents the renamed test (#217), so the identity
for the renamed test carries to `T`. -/
theorem sequentTest_vehicle_executionRaw_presentationEquivalent (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    (rayInjectiveExecutionRaw hMGU
        ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT).disjointUnion
          V) selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V)
        selectCT) := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  obtain ⟨eEx⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT) e
  obtain ⟨e₀⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT)
    (eEx.symm.disjointUnion (RawConstellation.PresentationEquiv.refl V))
  obtain ⟨e₁⟩ := renamedTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hR hV
  obtain ⟨e₂⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT)
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl V))
  exact ⟨e₀.trans (e₁.trans e₂)⟩

/-- **So the sequent's test with its adapters beside the vehicle, and its execution beside the
vehicle, have finitely many classes together.** -/
theorem sequentTest_vehicle_finiteClasses_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT).disjointUnion
        V).FiniteClasses selectCT ↔
      (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).FiniteClasses selectCT :=
  RawConstellation.FiniteClasses.iff_of_executionEquivalent hMGU
    (sequentTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hΓ ϕ hR hA hV)

/-- **And exactly one class together.** -/
theorem sequentTest_vehicle_singleClass_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT).disjointUnion
        V).SingleClass selectCT ↔
      (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).SingleClass selectCT :=
  RawConstellation.SingleClass.iff_of_executionEquivalent hMGU
    (sequentTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hΓ ϕ hR hA hV)

/-- **Lemma 5.2 for `⊥^fin` counting classes, in Prop 5.9's instance (i)**:
`Test(⊢ Γ)^ϕ ⊎ Φ ⊥^fin Ψ` exactly when `Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊥^fin Ψ`. -/
theorem sequentTest_vehicle_orthogonalFinClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFinClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalFinClasses selectCT
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V :=
  (sequentTest_vehicle_finiteClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV).symm

/-- **Lemma 5.2 for `⊥^1` counting classes, in Prop 5.9's instance (i).** -/
theorem sequentTest_vehicle_orthogonalOneClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOneClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalOneClasses selectCT
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V :=
  (sequentTest_vehicle_singleClass_iff hMGU hwf hcf hty hΓ ϕ hR hA hV).symm

/-- **The same for the vehicle against the sequent's test**, by symmetry, for `⊥^fin`
counting classes. -/
theorem vehicle_sequentTest_orthogonalFinClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFinClasses selectCT V ((sequentTest Γ ϕ).disjointUnion A) ↔
      OrthogonalFinClasses selectCT V
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  rw [orthogonalFinClasses_comm selectCT V, orthogonalFinClasses_comm selectCT V]
  exact sequentTest_vehicle_orthogonalFinClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV

/-- **The same for the vehicle against the sequent's test**, by symmetry, for `⊥^1` counting
classes. -/
theorem vehicle_sequentTest_orthogonalOneClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOneClasses selectCT V ((sequentTest Γ ϕ).disjointUnion A) ↔
      OrthogonalOneClasses selectCT V
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  rw [orthogonalOneClasses_comm selectCT V, orthogonalOneClasses_comm selectCT V]
  exact sequentTest_vehicle_orthogonalOneClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV

/-- **Lemma 5.12 for `⊥^fin` counting classes, in Prop 5.9's instance (i)**: the behaviour
`{Ψ}^⊥` of the vehicle contains `Test(⊢ Γ)^ϕ ⊎ Φ` exactly when it contains its execution. -/
theorem sequentTest_lemma5_12_orthogonalFinClasses (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
        ((sequentTest Γ ϕ).disjointUnion A) ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  refine lemma5_12_orthogonalFinClasses_of_executions hMGU ?_
  rintro _ rfl
  exact sequentTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hΓ ϕ hR hA hV

/-- **Lemma 5.12 for `⊥^1` counting classes, in Prop 5.9's instance (i).** -/
theorem sequentTest_lemma5_12_orthogonalOneClasses (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
        ((sequentTest Γ ϕ).disjointUnion A) ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
        (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) := by
  refine lemma5_12_orthogonalOneClasses_of_executions hMGU ?_
  rintro _ rfl
  exact sequentTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hΓ ϕ hR hA hV

/-! ## Instance (ii), with nothing assumed constructed -/

/-- **Lemma 5.2's instance (ii), counting classes, with nothing assumed constructed**: for a
well-formed, well-typed, cut-free structure and a switching with one choice for each par link,
the test `Φ` and the vehicle `Ψ` exist, and `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent
presentations. -/
theorem test_vehicle_executionRaw_presentationEquivalent_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
          selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hΦ hΨ⟩

/-- **Lemma 5.2 for `⊥^fin` counting classes, for a test against its vehicle, with nothing
assumed constructed**: `Φ ⊥^fin Ψ` exactly when `Ex(Φ) ⊥^fin Ψ`. -/
theorem test_vehicle_orthogonalFinClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (OrthogonalFinClasses selectCT Φ Ψ ↔
        OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_vehicle_orthogonalFinClasses_iff hMGU hwf hcf hΦ hΨ⟩

/-- **Lemma 5.2 for `⊥^1` counting classes, for a test against its vehicle, with nothing
assumed constructed.** -/
theorem test_vehicle_orthogonalOneClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (OrthogonalOneClasses selectCT Φ Ψ ↔
        OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_vehicle_orthogonalOneClasses_iff hMGU hwf hcf hΦ hΨ⟩

/-- **Lemma 5.12 for `⊥^fin` counting classes, for the tests, with nothing assumed
constructed**: the behaviour `{Ψ}^⊥` of the vehicle contains the test `Φ` exactly when it
contains `Ex(Φ)`. -/
theorem test_lemma5_12_orthogonalFinClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_lemma5_12_orthogonalFinClasses hMGU hwf hcf hΦ hΨ⟩

/-- **Lemma 5.12 for `⊥^1` counting classes, for the tests, with nothing assumed
constructed.** -/
theorem test_lemma5_12_orthogonalOneClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {choices : List Bool} (hlen : choices.length = p.pars.length) :
    ∃ Φ Ψ : RawConstellation signature, p.test? choices = some Φ ∧ p.testVehicle? = some Ψ ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ)
          (rayInjectiveExecutionRaw hMGU Φ selectCT)) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hlen)
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨Φ, Ψ, hΦ, hΨ, test_lemma5_12_orthogonalOneClasses hMGU hwf hcf hΦ hΨ⟩

/-! ## Instance (i), with nothing assumed constructed -/

/-- **Instance (i) against instance (ii) for `⊥^fin` counting classes, with nothing assumed
constructed**: the structure's test, its adapters and its vehicle exist, and `Test(⊢ Γ)^ϕ ⊎ Φ`
is `⊥^fin` to the vehicle, counting classes, exactly when the structure's test is. -/
theorem sequentTest_test_orthogonalFinClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature, p.test? (p.switchingOf ϕ) = some R ∧
      p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT R V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨R, A, V, hR, hA, hV,
    sequentTest_test_orthogonalFinClasses_iff hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Instance (i) against instance (ii) for `⊥^1` counting classes, with nothing assumed
constructed.** -/
theorem sequentTest_test_orthogonalOneClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ R A V : RawConstellation signature, p.test? (p.switchingOf ϕ) = some R ∧
      p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT R V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨R, A, V, hR, hA, hV,
    sequentTest_test_orthogonalOneClasses_iff hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.2's instance (i), counting classes, with nothing assumed constructed**: for a
switching `ϕ` of `ST(⊢ Γ)`, the adapters `Φ` and the vehicle `Ψ` exist, and with
`T = Test(⊢ Γ)^ϕ ⊎ Φ`, `Ex(Ex(T) ⊎ Ψ)` and `Ex(T ⊎ Ψ)` are equivalent presentations. -/
theorem sequentTest_vehicle_executionRaw_presentationEquivalent_of_wellTyped
    (hwf : p.WellFormed = true) (hcf : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (rayInjectiveExecutionRaw hMGU
          ((rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A)
            selectCT).disjointUnion V) selectCT).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V)
          selectCT) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV,
    sequentTest_vehicle_executionRaw_presentationEquivalent hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.2 for `⊥^fin` counting classes, in Prop 5.9's instance (i), with nothing
assumed constructed**: `Test(⊢ Γ)^ϕ ⊎ Φ ⊥^fin Ψ` exactly when `Ex(Test(⊢ Γ)^ϕ ⊎ Φ) ⊥^fin Ψ`. -/
theorem sequentTest_vehicle_orthogonalFinClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalFinClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalFinClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV,
    sequentTest_vehicle_orthogonalFinClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.2 for `⊥^1` counting classes, in Prop 5.9's instance (i), with nothing assumed
constructed.** -/
theorem sequentTest_vehicle_orthogonalOneClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (OrthogonalOneClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
        OrthogonalOneClasses selectCT
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT) V) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV,
    sequentTest_vehicle_orthogonalOneClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.12 for `⊥^fin` counting classes, in Prop 5.9's instance (i), with nothing
assumed constructed**: the behaviour `{Ψ}^⊥` of the vehicle contains `Test(⊢ Γ)^ϕ ⊎ Φ` exactly
when it contains its execution. -/
theorem sequentTest_lemma5_12_orthogonalFinClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest Γ ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT)) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV,
    sequentTest_lemma5_12_orthogonalFinClasses hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

/-- **Lemma 5.12 for `⊥^1` counting classes, in Prop 5.9's instance (i), with nothing assumed
constructed.** -/
theorem sequentTest_lemma5_12_orthogonalOneClasses_of_wellTyped (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool) :
    ∃ A V : RawConstellation signature, p.adapters? = some A ∧ p.testVehicle? = some V ∧
      (PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          ((sequentTest Γ ϕ).disjointUnion A) ↔
        PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = V)
          (rayInjectiveExecutionRaw hMGU ((sequentTest Γ ϕ).disjointUnion A) selectCT)) := by
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨A, V, hA, hV,
    sequentTest_lemma5_12_orthogonalOneClasses hMGU hwf hcf hty hΓ ϕ hR hA hV⟩

end ProofStructure

end TranscendentalSyntax.MLL
