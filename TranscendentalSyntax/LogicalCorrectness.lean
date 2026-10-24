import TranscendentalSyntax.StellarCorrectnessMix

/-!
# Logical correctness through the type of a sequent: ES2022 Prop 5.9

ES2022 Prop 5.9 reformulates logical correctness with the tests of a sequent:
"A cut-free proof-structure `S` is MLL-certifiable if and only if there exists a sequent `⊢ Γ`
and a constellation of adapters `Φ` such that `⊢ +t.Φ^ax_S : Γ` with `⊥ ∈ {⊥^1, ⊥^R}`. The same
statement holds for MLL+MIX w.r.t. `⊥^fin`." Its proof goes from the sequent's tests to the
structure's by Prop 5.7 and Lemma 5.2, and concludes with Cor 4.32.

- **Def 5.8's typing** (`sequentType O Γ A`): the constellations orthogonal, for `O`, to every
  test of `⊢ Γ` beside the adapters `A` (Def 5.4's `Test(⊢ Γ)^ϕ`, `sequentTest`). It is the
  orthogonal of a pre-behaviour, so a behaviour (`sequentType_isBehaviour`). Membership is test
  by test (`sequentType_iff`).
- **From the structure's tests to the sequent's** (`ProofStructure.forall_tests_iff_sequentType`):
  for a well-formed, well-typed, cut-free structure, a relation holding between every one of its
  tests and its vehicle holds between every test of its sequent beside its adapters and the
  vehicle, given the transfer of one test to the other. Every switching of the sequent gives
  one of the structure (`ProofStructure.switchingOf`), and every switching of the structure
  comes from one of the sequent (#222's `ProofStructure.exists_switchingOf`).
- **Prop 5.9, with the structure's own sequent and adapters**, for a well-formed, well-typed,
  cut-free structure, its conclusions' labels `Γ`, its adapters `A` (#216's
  `ProofStructure.adapters?`, as Prop 5.7's proof builds them) and its vehicle `V = +t.Φ^ax_S`:
  - `⊥^1`, counting classes: MLL-correct exactly when the structure has a live position and `V`
    has the type `⊢ Γ` (`ProofStructure.correctMLL_iff_sequentType_orthogonalOneClasses`);
  - `⊥^1`, on sets of entries, for a structure with a conclusion
    (`ProofStructure.correctMLL_iff_sequentType_orthogonalOne`);
  - `⊥^R`, counting classes (`ProofStructure.correctMLL_iff_sequentType_orthogonalRootsClasses`),
    and on sets of entries for a structure with a conclusion
    (`ProofStructure.correctMLL_iff_sequentType_orthogonalRoots`), with #204's `Roots`, as
    printed;
  - MLL+MIX with `⊥^fin`, counting classes
    (`ProofStructure.correctMIX_iff_sequentType_orthogonalFinClasses`) and on sets of entries
    (`ProofStructure.correctMIX_iff_sequentType_orthogonalFin`, #242).

  The transfers are #224's and #217's instance (i) of Lemma 5.2 against #222's instance (ii):
  the sequent's test beside its adapters is orthogonal to the vehicle exactly when the
  structure's test is. The structure's side is #240's Cor 4.32 for every switching
  (`ProofStructure.correctMLL_iff_orthogonalOneClasses`,
  `ProofStructure.correctMLL_iff_orthogonalOne`, #240's `⊥^R` forms) and the MLL+MIX criterion
  (#240, #242).
- **The roots of a sequent's test** (`sequentRoots`, `sequentTest_rootRays`): its tree stars'
  rays all have colours (`treeStars_ray`), and its conclusion stars give
  `q_{(0, [])}(X), …, q_{(k−1, [])}(X)`, in order. The adapters' and the vehicle's rays have
  colours too (`ProofStructure.adapters_uncolouredRaysAt`,
  `ProofStructure.testVehicle_uncolouredRaysAt`). So `Roots` of the sequent's side is the
  structure's star of roots renamed by #217's `μ` (`ProofStructure.sequentUnion_roots`), and
  `⊥^R` transfers like `⊥^1`, counting classes and on sets
  (`ProofStructure.sequentTest_test_orthogonalRootsClasses_iff`,
  `ProofStructure.sequentTest_test_orthogonalRoots_iff`).
- **Prop 5.9's (⇒), as printed** (`ProofStructure.exists_sequentType_of_correctMLL`,
  `ProofStructure.exists_sequentType_of_correctMIX`): an MLL-correct structure has a sequent
  and adapters, adapters in Def 5.6's sense for its vehicle beside every test of the sequent,
  for which its vehicle is typed for `⊥^1` and `⊥^R`, in both readings; an MLL+MIX-correct one,
  for `⊥^fin`.

**The (⇐) of Prop 5.9, read literally, fails.** It quantifies over every sequent and every
constellation of adapters, and Def 5.6 allows any star of two rays whose opposites occur. The
vehicle and the adapters of a structure see its axioms only through their addresses, and an
address does not tell a tensor from a par. So ES2022 Figure 29, an axiom under a tensor, which
is not MLL-correct, has the vehicle and the adapters of its twin with a par, which is: its
vehicle, with its own adapters, has the type `⊢ X⊥ ⅋ X` for `⊥^1`, `⊥^R` and `⊥^fin`, in both
readings (`LogicalCorrectnessExamples.prop5_9_literal_fails`). The proof of Prop 5.9 takes the
sequent and the adapters that Prop 5.7 builds from `S`, and with those the equivalence holds,
as above. By hand, not formalised: with the structure's own sequent but other adapters it fails
too, since adapters can attach the axioms' ends to the atoms of a correct linking of the same
sequent, for example `⊢ X⊥, X ⊗ (X⊥ ⅋ X)` linked crosswise.

**Def 5.8's adapters.** "For a set of adapters" can be read with ∃ or with ∀. Under ∀, by hand,
the empty set of adapters already breaks (⇒) for `⊥^1` and `⊥^R`: nothing then links the vehicle
to the test, so their union has more than one class. Under ∃, the literal (⇐) fails, as above.
The theorems here take a third reading: the structure's own adapters, as Prop 5.7's proof builds
them (`ProofStructure.adapters?`).

The thesis's counterpart, §69.23 (tel-04179276v2), differs from ES2022's Prop 5.9. It types
against `Ex(Φ^φ_{⊢Γ} ⊎ Φ_µ)^⊥` (§69.22), with the head-polarised vehicle `Φ^ax+`, and asks of
an adapter `[r, r′]` that `op(r)` and `op(r′)` not be dual (§69.19). That version is not
formalised.

Scope: ES2022 Defs 5.4–5.8 and Prop 5.9, for well-formed, well-typed, cut-free structures, with
`SequentTests`' reading of Def 5.4 (#216), on the ray-injective reconstruction of ES2022's
execution, with entries under `hMGU`. `CorrectMLL` and `CorrectMIX` are the criterion's
conditions. ES2022 identifies them with MLL- and MLL+MIX-certifiability (Def 4.24) through Thms
4.26 and 4.25, which it cites without proving them. Those need at least a typing, since they
fail for unlabelled structures with cuts (`CertifiabilityExamples.untypedCorrect`,
`Calibration`, #250), and, for MLL+MIX, a nonempty structure (`ProofStructures`).
`Roots` is #204's, as printed, for the presentations at hand: the sequent's test beside the
adapters and the vehicle, and the structure's test beside the vehicle. Not here: structures with
cuts (#243 has Thm 4.31 with cuts).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Def 5.8's typing -/

/-- **The type of a sequent** (ES2022 Def 5.8), for an orthogonality `O` and a constellation of
adapters `A`: the constellations orthogonal, for `O`, to every test of `⊢ Γ` beside `A`, the
orthogonal of `Tests(⊢ Γ)` with `A` (Def 5.4). `⊢ Φ : Γ` is `sequentType O Γ A Φ`, with `A` a
parameter: Prop 5.9 quantifies over it existentially, and the theorems below take the
structure's own adapters.

Caution: that a structure's vehicle has *some* type does not make the structure correct.
The criterion holds only for the structure's own sequent and adapters, as the theorems below
assume (`hΓ`, `hA`, `hV`): Figure 29's own vehicle and adapters type it by the correct
`⊢ X⊥ ⅋ X` (`LogicalCorrectnessExamples.prop5_9_literal_fails`). -/
def sequentType (O : RawConstellation signature → RawConstellation signature → Prop)
    (Γ : List Formula) (A : RawConstellation signature) : PreBehaviour signature :=
  PreBehaviour.orthogonal O fun T => ∃ ϕ : SequentVertex → Bool,
    T = (sequentTest Γ ϕ).disjointUnion A

/-- **Membership of a sequent's type, test by test.** -/
theorem sequentType_iff {O : RawConstellation signature → RawConstellation signature → Prop}
    {Γ : List Formula} {A Φ : RawConstellation signature} :
    sequentType O Γ A Φ ↔ ∀ ϕ : SequentVertex → Bool, O ((sequentTest Γ ϕ).disjointUnion A) Φ :=
  ⟨fun h ϕ => h _ ⟨ϕ, rfl⟩, by rintro h _ ⟨ϕ, rfl⟩; exact h ϕ⟩

/-- **The type of a sequent is a behaviour** (Def 5.11). -/
theorem sequentType_isBehaviour
    (O : RawConstellation signature → RawConstellation signature → Prop) (Γ : List Formula)
    (A : RawConstellation signature) : PreBehaviour.IsBehaviour O (sequentType O Γ A) :=
  ⟨_, rfl⟩

/-! ## The roots of a sequent's test -/

/-- **The roots of a sequent of `k` formulas**, `q_{(0, [])}(X), …, q_{(k−1, [])}(X)`: the
uncoloured rays of its conclusion stars, in order. -/
def sequentRoots (k : Nat) : List (Term signature) :=
  (List.range k).map fun i => vertexTerm (i, []) X

/-- Two stars given by equally many rays, ray by ray equal, are equal. -/
private theorem rawStar_eq_of_cast {k l : Nat} (h : k = l) {f : Fin k → Term signature}
    {g : Fin l → Term signature} (hfg : ∀ i, f i = g (Fin.cast h i)) :
    (⟨k, f⟩ : RawStar signature) = ⟨l, g⟩ := by
  subst h
  have hfg' : f = g := funext fun i => (hfg i).trans (congrArg g (Fin.ext rfl))
  rw [hfg']

/-- `q_w(X)` has no colour. -/
private theorem plainTerm_vertexTerm_X (w : SequentVertex) : PlainTerm (vertexTerm w X) :=
  .app _ _ fun _ => plainTerm_X

/-- **Every ray of a star of a sequent's syntax tree is `±c.q_w(g·X)`.** -/
theorem treeStars_ray (ϕ : SequentVertex → Bool) (i : Nat) :
    ∀ (B : Formula) (π : List Branch) (s : RawStar signature), s ∈ treeStars ϕ i B π →
      ∀ k, ∃ (b : Bool) (w : SequentVertex), s.2 k = vertexRay b w
  | .atom _, _, _, hs => by cases hs
  | .negAtom _, _, _, hs => by cases hs
  | .tensor B₁ B₂, π, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · intro k
        change ∃ (b : Bool) (w : SequentVertex), (if k.val = 0 then _ else if k.val = 1 then _
          else _) = _
        split
        · exact ⟨_, _, rfl⟩
        · split
          · exact ⟨_, _, rfl⟩
          · exact ⟨_, _, rfl⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact treeStars_ray ϕ i B₁ _ s hs
        · exact treeStars_ray ϕ i B₂ _ s hs
  | .par B₁ B₂, π, s, hs => by
      rcases List.mem_append.mp hs with hs | hs
      · unfold parVertexStars at hs
        split at hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact fun _ => ⟨_, _, rfl⟩
          · rcases List.mem_cons.mp hs with rfl | hs
            · intro k
              change ∃ (b : Bool) (w : SequentVertex), (if k.val = 0 then _ else _) = _
              split <;> exact ⟨_, _, rfl⟩
            · cases hs
        · rcases List.mem_cons.mp hs with rfl | hs
          · intro k
            change ∃ (b : Bool) (w : SequentVertex), (if k.val = 0 then _ else _) = _
            split <;> exact ⟨_, _, rfl⟩
          · rcases List.mem_cons.mp hs with rfl | hs
            · exact fun _ => ⟨_, _, rfl⟩
            · cases hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact treeStars_ray ϕ i B₁ _ s hs
        · exact treeStars_ray ϕ i B₂ _ s hs

/-- A list's stars of one ray each, `[f a]`, flatten to the list of their rays. -/
private theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) :
    ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, flatMap_singleton_eq_map f l]; rfl

/-- **The uncoloured rays of a sequent's test** below a bound past its stars are its roots:
its tree stars' rays all have colours, and each conclusion star has the one uncoloured ray
`q_{(i, [])}(X)`. -/
theorem sequentTest_rootRays (Γ : List Formula) (ϕ : SequentVertex → Bool) {K : Nat}
    (hK : ((Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
      (List.range Γ.length).map conclusionVertexStar).length ≤ K) :
    (sequentTest Γ ϕ).rootRays K = sequentRoots Γ.length := by
  unfold sequentTest
  rw [rootRays_ofList, List.take_of_length_le hK, List.flatMap_append]
  have htree : (Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []).flatMap
      (fun s => (starRays s.1 s.2).filter fun t => !t.hasColour) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro s hs
    obtain ⟨ai, -, hai⟩ := List.mem_flatMap.mp hs
    apply filter_starRays_eq_nil
    intro k
    obtain ⟨b, w, hw⟩ := treeStars_ray ϕ ai.2 ai.1 [] s hai k
    rw [hw]
    rfl
  rw [htree, List.nil_append, List.flatMap_map]
  have hconc : ∀ i : Nat, (starRays (conclusionVertexStar i).1 (conclusionVertexStar i).2).filter
      (fun t => !t.hasColour) = [vertexTerm (i, []) X] := by
    intro i
    change [vertexRay false (i, []), vertexTerm (i, []) X].filter (fun t => !t.hasColour) = _
    rw [List.filter_cons, List.filter_cons, List.filter_nil,
      PlainTerm.hasColour_eq_false (plainTerm_vertexTerm_X (i, []))]
    rfl
  unfold sequentRoots
  rw [← flatMap_singleton_eq_map]
  exact congrArg (fun g => List.flatMap g (List.range Γ.length)) (funext hconc)

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## From the structure's tests to its sequent's -/

/-- **A relation between every test of a structure and its vehicle is one between every test of
its sequent, beside its adapters, and the vehicle**, given the transfer of each test of the
sequent to the structure's test for the switching it gives. Every switching of the sequent gives
one of the structure (`switchingOf`), and every switching of the structure comes from one of the
sequent (#222's `exists_switchingOf`). -/
theorem forall_tests_iff_sequentType (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    {A V : RawConstellation signature} (hV : p.testVehicle? = some V)
    {O O' : RawConstellation signature → RawConstellation signature → Prop}
    (htr : ∀ (ϕ : SequentVertex → Bool) {R : RawConstellation signature},
      p.test? (p.switchingOf ϕ) = some R → (O ((sequentTest Γ ϕ).disjointUnion A) V ↔ O' R V)) :
    (∀ (choices : List Bool) (R V' : RawConstellation signature), p.test? choices = some R →
        p.testVehicle? = some V' → O' R V') ↔ sequentType O Γ A V := by
  rw [sequentType_iff]
  constructor
  · intro h ϕ
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
    exact (htr ϕ hR).mpr (h _ R V hR hV)
  · intro h choices R V' hR hV'
    obtain rfl : V' = V := Option.some.inj (hV'.symm.trans hV)
    obtain ⟨ϕ, hϕ⟩ := exists_switchingOf hwf hcf hty (test?_stars hR).1
    have hR' : p.test? (p.switchingOf ϕ) = some R := by rw [hϕ]; exact hR
    exact (htr ϕ hR').mp (h ϕ)

/-! ## The structure's side: Cor 4.32 for every switching -/

/-- **MLL-correctness through `⊥^1`, counting classes** (#240's Cor 4.32, second point, for
every switching): a well-formed, well-typed, cut-free structure is MLL-correct exactly when it
has a live position and every test of it is `⊥^1` to its vehicle, counting classes. -/
theorem correctMLL_iff_orthogonalOneClasses (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V → OrthogonalOneClasses selectCT R V := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    exact ⟨hne, fun choices R V hR hV => (forest_connected_iff_orthogonalOneClasses hwf hcf hR hV
      hne).mp (h choices (test?_stars hR).1)⟩
  · rintro ⟨hne, h⟩
    refine ⟨hwf, hne, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (forest_connected_iff_orthogonalOneClasses hwf hcf hR hV hne).mpr (h c R V hR hV)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **MLL-correctness through `⊥^1`, on sets of entries**, for a structure with a conclusion. -/
theorem correctMLL_iff_orthogonalOne (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hc : p.conclusions ≠ []) :
    p.CorrectMLL = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V → OrthogonalOne hMGU selectCT R V := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, -, h⟩ choices R V hR hV
    exact (forest_connected_iff_orthogonalOne hMGU hwf hcf hR hV hc).mp
      (h choices (test?_stars hR).1)
  · intro h
    refine ⟨hwf, live_ne_nil_of_conclusions hc, fun c hc' => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc')
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (forest_connected_iff_orthogonalOne hMGU hwf hcf hR hV hc).mpr (h c R V hR hV)

/-! ## ES2022 Prop 5.9 -/

/-- **ES2022 Prop 5.9 for `⊥^1`, counting classes, with the structure's own sequent and
adapters**: a well-formed, well-typed, cut-free structure, with its conclusions labelled by `Γ`,
its adapters `A` and its vehicle `V = +t.Φ^ax_S`, is MLL-correct exactly when it has a live
position and `V` has the type `⊢ Γ` with `A`, `⊢ V : Γ`, for `⊥^1` counting classes (thesis
§69.4). -/
theorem correctMLL_iff_sequentType_orthogonalOneClasses (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {A V : RawConstellation signature}
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧ sequentType (OrthogonalOneClasses selectCT) Γ A V := by
  rw [correctMLL_iff_orthogonalOneClasses hwf hcf hty, forall_tests_iff_sequentType hwf hcf hty hV
    fun ϕ {_} hR => sequentTest_test_orthogonalOneClasses_iff hwf hcf hty hΓ ϕ hR hA hV]

/-- **ES2022 Prop 5.9 for `⊥^1`, on sets of entries, with the structure's own sequent and
adapters**, for a structure with a conclusion (ES2022 Def 2.27's execution as a set). -/
theorem correctMLL_iff_sequentType_orthogonalOne (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (hc : p.conclusions ≠ [])
    {A V : RawConstellation signature} (hA : p.adapters? = some A)
    (hV : p.testVehicle? = some V) :
    p.CorrectMLL = true ↔ sequentType (OrthogonalOne hMGU selectCT) Γ A V := by
  rw [correctMLL_iff_orthogonalOne hMGU hwf hcf hty hc, forall_tests_iff_sequentType hwf hcf hty hV
    fun ϕ {_} hR => sequentTest_test_orthogonalOne_iff hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-- **ES2022 Prop 5.9 for MLL+MIX, `⊥^fin` counting classes, with the structure's own sequent and
adapters**: MLL+MIX-correct exactly when `⊢ V : Γ` for `⊥^fin` counting classes (#240's
criterion). -/
theorem correctMIX_iff_sequentType_orthogonalFinClasses (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {A V : RawConstellation signature}
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    p.CorrectMIX = true ↔ sequentType (OrthogonalFinClasses selectCT) Γ A V := by
  rw [correctMIX_iff_orthogonalFinClasses hwf hcf hty, forall_tests_iff_sequentType hwf hcf hty hV
    fun ϕ {_} hR => sequentTest_test_orthogonalFinClasses_iff hwf hcf hty hΓ ϕ hR hA hV]

/-- **ES2022 Prop 5.9 for MLL+MIX, `⊥^fin` on sets of entries, with the structure's own sequent
and adapters** (#242's criterion on sets). -/
theorem correctMIX_iff_sequentType_orthogonalFin (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {A V : RawConstellation signature}
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    p.CorrectMIX = true ↔ sequentType (OrthogonalFin hMGU selectCT) Γ A V := by
  rw [correctMIX_iff_orthogonalFin hMGU hwf hcf hty, forall_tests_iff_sequentType hwf hcf hty hV
    fun ϕ {_} hR => sequentTest_test_orthogonalFin_iff hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-! ## `⊥^R`: the roots on the sequent's side -/

/-- The stars of a list are below its length. -/
private theorem ofList_supportBelow (L : List (RawStar signature)) :
    (RawConstellation.ofList L).SupportBelow L.length := fun i hi =>
  Nat.lt_of_not_le fun hle => by
    change (L[i]?).isSome = true at hi
    rw [List.getElem?_eq_none hle] at hi
    cases hi

/-- The adapters of a structure are the constellation of a list of stars, each an atom's
`[−t.addr_S(v, X), +c.q_w(g·X)]`. -/
private theorem adapters?_stars {A : RawConstellation signature} (hA : p.adapters? = some A) :
    ∃ M : List (RawStar signature),
      (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.adapter? = some M ∧
        A = RawConstellation.ofList M := by
  unfold adapters? at hA
  cases hM : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.adapter? with
  | none => simp [hM] at hA
  | some M =>
      simp only [hM, Option.map_some, Option.some.injEq] at hA
      exact ⟨M, rfl, hA.symm⟩

/-- **The rays of a structure's adapters all have colours.** -/
theorem adapters_uncolouredRaysAt {A : RawConstellation signature} (hA : p.adapters? = some A)
    (i : Nat) : A.uncolouredRaysAt i = [] := by
  obtain ⟨M, hM, rfl⟩ := adapters?_stars hA
  unfold RawConstellation.uncolouredRaysAt
  cases hi : (RawConstellation.ofList M) i with
  | none => rfl
  | some s =>
      change M[i]? = some s at hi
      apply filter_starRays_eq_nil
      obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hM s (List.mem_of_getElem? hi)
      unfold adapter? at hv
      cases ha : p.address? v with
      | none => simp [ha] at hv
      | some cρ =>
          simp only [ha, Option.map_some, Option.some.injEq] at hv
          subst hv
          intro k
          change (if k.val = 0 then _ else _ : Term signature).hasColour = true
          split <;> rfl

/-- **The rays of a structure's vehicle `+t.Φ^ax_S` all have colours.** -/
theorem testVehicle_uncolouredRaysAt {V : RawConstellation signature}
    (hV : p.testVehicle? = some V) (i : Nat) : V.uncolouredRaysAt i = [] := by
  unfold RawConstellation.uncolouredRaysAt
  cases hi : V i with
  | none => rfl
  | some st =>
      apply filter_starRays_eq_nil
      intro k
      obtain ⟨c, π, hc⟩ := testVehicle?_star hV hi k
      rw [hc]
      rfl

/-- **A bound of the support of a sequent's test beside a structure's adapters and vehicle**,
past the test's stars. -/
private theorem sequentUnion_supportBelow {Γ : List Formula} (ϕ : SequentVertex → Bool)
    {A V : RawConstellation signature} (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    ∃ K, ((Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
        (List.range Γ.length).map conclusionVertexStar).length ≤ K ∧
      (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).SupportBelow (2 * (2 * K)) := by
  obtain ⟨MA, -, rfl⟩ := adapters?_stars hA
  obtain ⟨MV, -, rfl⟩ := testVehicle?_stars hV
  refine ⟨((Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
      (List.range Γ.length).map conclusionVertexStar).length + MA.length + MV.length + 1,
    by omega, ?_⟩
  exact (((ofList_supportBelow _).disjointUnion (ofList_supportBelow MA)).disjointUnion
    (ofList_supportBelow MV)).mono (by omega)

/-- **`Roots` of a sequent's test beside a structure's adapters and vehicle**, below any bound of
its support, is the structure's star of roots renamed by #217's `μ`:
`[q_{(0, [])}(X), …, q_{(k−1, [])}(X)]`, a conclusion `c` being named `(i, [])` for its index
`i`. -/
theorem sequentUnion_roots (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : SequentVertex → Bool) {A V : RawConstellation signature} (hA : p.adapters? = some A)
    (hV : p.testVehicle? = some V) {N : Nat}
    (hN : (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).SupportBelow N) :
    (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).roots N =
      UnorderedAlphaStar.mapHeads (testRenaming hwf hcf) (rootsStar p) := by
  obtain ⟨K, hK, hK₀⟩ := sequentUnion_supportBelow ϕ hA hV
  rw [RawConstellation.roots_eq_of_supportBelow hN hK₀]
  unfold RawConstellation.roots
  rw [rootRays_disjointUnion_of_coloured (testVehicle_uncolouredRaysAt hV),
    rootRays_disjointUnion_of_coloured (adapters_uncolouredRaysAt hA), sequentTest_rootRays Γ ϕ hK]
  unfold rootsStar
  rw [UnorderedAlphaStar.mapHeads_mk]
  have hnd : p.conclusions.Nodup :=
    List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
  have hlen : (sequentRoots Γ.length).length = (conclusionRoots p).length := by
    simp [sequentRoots, conclusionRoots, ← hΓ]
  refine congrArg (Quotient.mk _) (rawStar_eq_of_cast hlen fun i => ?_)
  have hi : i.val < p.conclusions.length := by
    have := i.isLt
    simp only [sequentRoots, List.length_map, List.length_range, ← hΓ] at this
    exact this
  have hc : p.conclusions[i.val] ∈ p.conclusions := List.getElem_mem hi
  have hname : p.name? p.conclusions[i.val] = some (i.val, []) := by
    rw [name?_conclusion hc, hnd.idxOf_getElem i.val hi]
  change (sequentRoots Γ.length).get i =
    (testRenaming hwf hcf).term ((conclusionRoots p).get (Fin.cast hlen i))
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [sequentRoots, conclusionRoots, List.getElem_map, List.getElem_range]
  change vertexTerm (i.val, []) X =
    testRename (testRenaming hwf hcf) (located p.conclusions[i.val] X)
  rw [testRename_located hwf hcf (List.mem_filter.mp hc).1 (by rw [hname]; rfl), nameOf_eq hname]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`⊥^R` to the vehicle, counting classes: the sequent's test beside its adapters exactly when
the structure's test** (Lemma 5.2's instance (i) against (ii)). The classes correspond one to one
(#224), the entries are renamed by `μ` (#217), and so are the roots (`sequentUnion_roots`). -/
theorem sequentTest_test_orthogonalRootsClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalRootsClasses hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalRootsClasses hMGU selectCT R V := by
  have hsingle := sequentTest_test_singleClass_iff hwf hcf hty hΓ ϕ hR hA hV
  have hent := sequentTest_test_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV
  constructor
  · rintro ⟨N, hN, d, hd, he⟩
    rw [sequentUnion_roots hwf hcf hΓ ϕ hA hV hN] at he
    obtain ⟨d', hd'⟩ := hsingle.mp ⟨d, hd⟩
    obtain ⟨Nr, hNr⟩ := test_vehicle_supportBelow hR hV
    refine ⟨Nr, hNr, d', hd', ?_⟩
    rw [union_roots hcf hR hV hNr]
    obtain ⟨t, ⟨d'', rfl⟩, ht⟩ := (hent _).mp ⟨d, rfl⟩
    rw [hd' d''] at ht
    exact UnorderedAlphaStar.mapHeads_injective _ (ht.trans he)
  · rintro ⟨N, hN, d', hd', he⟩
    rw [union_roots hcf hR hV hN] at he
    obtain ⟨d, hd⟩ := hsingle.mpr ⟨d', hd'⟩
    obtain ⟨K, -, hK₀⟩ := sequentUnion_supportBelow (Γ := Γ) ϕ hA hV
    refine ⟨_, hK₀, d, hd, ?_⟩
    rw [sequentUnion_roots hwf hcf hΓ ϕ hA hV hK₀]
    obtain ⟨t, ⟨d'', rfl⟩, ht⟩ := (hent _).mp ⟨d, rfl⟩
    rw [hd' d'', he] at ht
    exact ht.symm

/-- **`⊥^R` to the vehicle, on sets of entries: the sequent's test beside its adapters exactly
when the structure's test.** -/
theorem sequentTest_test_orthogonalRoots_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalRoots hMGU selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalRoots hMGU selectCT R V := by
  have hent := sequentTest_test_vehicle_entries hMGU hwf hcf hty hΓ ϕ hR hA hV
  constructor
  · rintro ⟨N, hN, h⟩
    rw [sequentUnion_roots hwf hcf hΓ ϕ hA hV hN] at h
    obtain ⟨Nr, hNr⟩ := test_vehicle_supportBelow hR hV
    refine ⟨Nr, hNr, fun t => ?_⟩
    rw [union_roots hcf hR hV hNr]
    constructor
    · intro ht
      exact UnorderedAlphaStar.mapHeads_injective _ ((h _).mp ((hent _).mpr ⟨t, ht, rfl⟩))
    · rintro rfl
      obtain ⟨t', ht', heq⟩ := (hent _).mp ((h _).mpr rfl)
      rw [UnorderedAlphaStar.mapHeads_injective _ heq] at ht'
      exact ht'
  · rintro ⟨N, hN, h⟩
    rw [union_roots hcf hR hV hN] at h
    obtain ⟨K, -, hK₀⟩ := sequentUnion_supportBelow (Γ := Γ) ϕ hA hV
    refine ⟨_, hK₀, fun s => ?_⟩
    rw [sequentUnion_roots hwf hcf hΓ ϕ hA hV hK₀, hent s]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [(h t).mp ht]
    · rintro rfl
      exact ⟨_, (h _).mpr rfl, rfl⟩

/-- **ES2022 Prop 5.9 for `⊥^R`, counting classes, with the structure's own sequent and
adapters**: MLL-correct exactly when the structure has a live position and `⊢ V : Γ` for `⊥^R`
counting classes, #204's `Roots` as printed. -/
theorem correctMLL_iff_sequentType_orthogonalRootsClasses (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {A V : RawConstellation signature}
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    p.CorrectMLL = true ↔
      p.live ≠ [] ∧ sequentType (OrthogonalRootsClasses hMGU selectCT) Γ A V := by
  rw [correctMLL_iff_orthogonalRootsClasses hMGU hwf hcf hty, forall_tests_iff_sequentType hwf hcf
    hty hV fun ϕ {_} hR =>
      sequentTest_test_orthogonalRootsClasses_iff hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-- **ES2022 Prop 5.9 for `⊥^R`, on sets of entries, with the structure's own sequent and
adapters**, for a structure with a conclusion. -/
theorem correctMLL_iff_sequentType_orthogonalRoots (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (hc : p.conclusions ≠ [])
    {A V : RawConstellation signature} (hA : p.adapters? = some A)
    (hV : p.testVehicle? = some V) :
    p.CorrectMLL = true ↔ sequentType (OrthogonalRoots hMGU selectCT) Γ A V := by
  rw [correctMLL_iff_orthogonalRoots hMGU hwf hcf hty hc,
    forall_tests_iff_sequentType hwf hcf hty hV
      fun ϕ {_} hR => sequentTest_test_orthogonalRoots_iff hMGU hwf hcf hty hΓ ϕ hR hA hV]

/-! ## Prop 5.9's (⇒), as printed -/

/-- **ES2022 Prop 5.9's (⇒), as printed, for `⊥^1` and `⊥^R`**: an MLL-correct, well-formed,
well-typed, cut-free structure has a sequent and a constellation of adapters, adapters in Def
5.6's sense for its vehicle beside every test of the sequent, for which its vehicle is typed,
counting classes and on sets of entries: its conclusions' labels and its own adapters
(Prop 5.7). -/
theorem exists_sequentType_of_correctMLL (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (h : p.CorrectMLL = true) :
    ∃ (Γ : List Formula) (A V : RawConstellation signature), p.testVehicle? = some V ∧
      (∀ (ϕ : SequentVertex → Bool) {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest Γ ϕ)).IsAdapter s) ∧
      sequentType (OrthogonalOneClasses selectCT) Γ A V ∧
      sequentType (OrthogonalOne hMGU selectCT) Γ A V ∧
      sequentType (OrthogonalRootsClasses hMGU selectCT) Γ A V ∧
      sequentType (OrthogonalRoots hMGU selectCT) Γ A V := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  have hcl := ((correctMLL_iff_sequentType_orthogonalOneClasses hwf hcf hty rfl hA hV).mp h).2
  have hrc :=
    ((correctMLL_iff_sequentType_orthogonalRootsClasses hMGU hwf hcf hty rfl hA hV).mp h).2
  refine ⟨_, A, V, hV, fun ϕ _ _ hs => adapters_isAdapter_of_typed hwf hcf hty rfl hV hA ϕ hs,
    hcl, ?_, hrc, ?_⟩
  · rw [sequentType_iff] at hcl ⊢
    exact fun ϕ => OrthogonalOneClasses.orthogonalOne hMGU selectCT (hcl ϕ)
  · rw [sequentType_iff] at hrc ⊢
    exact fun ϕ => OrthogonalRootsClasses.orthogonalRoots hMGU selectCT (hrc ϕ)

/-- **ES2022 Prop 5.9's (⇒), as printed, for MLL+MIX and `⊥^fin`**, counting classes and on sets
of entries. -/
theorem exists_sequentType_of_correctMIX (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (h : p.CorrectMIX = true) :
    ∃ (Γ : List Formula) (A V : RawConstellation signature), p.testVehicle? = some V ∧
      (∀ (ϕ : SequentVertex → Bool) {i : Nat} {s : RawStar signature}, A i = some s →
        (V.disjointUnion (sequentTest Γ ϕ)).IsAdapter s) ∧
      sequentType (OrthogonalFinClasses selectCT) Γ A V ∧
        sequentType (OrthogonalFin hMGU selectCT) Γ A V := by
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp (adapters?_isSome hwf hty)
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact ⟨_, A, V, hV, fun ϕ _ _ hs => adapters_isAdapter_of_typed hwf hcf hty rfl hV hA ϕ hs,
    (correctMIX_iff_sequentType_orthogonalFinClasses hwf hcf hty rfl hA hV).mp h,
    (correctMIX_iff_sequentType_orthogonalFin hMGU hwf hcf hty rfl hA hV).mp h⟩

end ProofStructure

end TranscendentalSyntax.MLL
