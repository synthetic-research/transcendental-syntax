import TranscendentalSyntax.PartialExecutionAbsorption
import TranscendentalSyntax.ProofStructureTestNormalisation

/-!
# The tests of proof-structures with cuts: absorbed links

ES2022 Def 4.27 adds to the test of a proof-structure a star `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]`
for each cut `e` (`ProofStructure.cutStar`). Its rays link to the test's `+c.p_u(g·X)` by
instantiating the cut star's own variable, `X := g·X′`, so the test is not renaming-linked
(`ProofStructure.test?_not_renamingLinked`), and #201's route to H1′, and with it #203's to
H2, holds only for cut-free structures. This module gives the route with cuts.

- **Absorbed links** (`ProofStructure.test?_absorbedLinked`, `PartialExecutionAbsorption`):
  with the cut stars' rays absorbed (`CutRay`) and `τ = g·X`. A cut star has only such rays,
  and its links are matchings: `+c.p_v(g·X)` is `−c.p_v(X)` with `X` replaced by `g·X`. So
  every diagram over a test is correct (`ProofStructure.test?_diagramsCorrect`), H1′ holds
  with `A = {±t}`, since a cut star has no `t`-ray
  (`ProofStructure.test?_renamesSelected_withCuts`), and with the unique partners of
  `ProofStructureTestNormalisation`, which count a cut star's rays as keys too, H2 holds for
  well-formed structures (`ProofStructure.test?_normalising_withCuts`).
- **Lemma 5.2's identity, as sets** (`ProofStructure.test_vehicle_entries_withCuts`): for a
  well-formed proof-structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`,
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, so `⊥^fin` and `⊥^1` on sets
  transfer (`ProofStructure.test_vehicle_orthogonalFin_iff_withCuts`, and the like). #204's
  statements without cuts (`ProofStructureOrthogonality`) are their case `p.cuts = []`.

The rest of the development with cuts sits beside the cut-free statements, which are its case
`p.cuts = []`: the rays of a test in `ProofStructureTestExecution`; their keys and unique
partners in `ProofStructureTestNormalisation`; the tree components in `ProofStructureTestTrees`,
a cut star having no positive ray; and Lemma 5.2's instance (ii) counting classes in
`ProofStructureTestClasses`, through #220's union theorem for correct diagrams, which the
absorbed links give.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for
well-formed proof-structures whose test and vehicle are constructed; no typing or
correctness. ES2022 Def 4.27 adds the cut stars; Prop 5.7 and Prop 5.9 concern cut-free
structures, Thm 4.31 does not. New implementation mathematics: the absorbed-link condition
and the counting of keys with cuts. Not here: the entries of components with cut stars
(#209's equal links fail at a cut star), the sequent's tests (Def 5.4), and Thm 4.31
(`StellarCorrectness`).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Absorbed links in a test -/

/-- A star whose rays are all cut stars' rays, or none is. -/
def CutHomogeneous (st : RawStar signature) : Prop :=
  (∀ k, CutRay (n := n) (st.2 k)) ∨ ∀ k, ¬ CutRay (n := n) (st.2 k)

theorem CutFreeTestStar.cutHomogeneous {st : RawStar signature}
    (h : CutFreeTestStar (n := n) st) : CutHomogeneous (n := n) st :=
  Or.inr fun k => (h k).not_cutRay

theorem cutStar_cutHomogeneous (e : Edge n) :
    CutHomogeneous (n := n) (ProofStructure.cutStar e) := by
  refine Or.inl fun k => ?_
  rcases cutStar_cutTestStar e k with h | ⟨v, hv⟩
  · change CutFreeTestRay (if k.val = 0 then coloured false (located e.1 X)
      else coloured false (located e.2 X)) at h
    by_cases h0 : k.val = 0
    · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at h
      exact absurd (cutRay_X e.1) h.not_cutRay
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at h
      exact absurd (cutRay_X e.2) h.not_cutRay
  · rw [hv]
    exact cutRay_X v

namespace ProofStructure

variable {p : ProofStructure n}

/-- **Every star of a test has all its rays cut stars' rays, or none.** -/
theorem test?_cutHomogeneous {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ s ∈ L, CutHomogeneous (n := n) s :=
  test?_forall (fun _ _ hv => (atomTestStar?_cutFree hv).cutHomogeneous)
    (fun _ => (cutFreeTestStar_ternary (cutFreeTestRay_c false _) (cutFreeTestRay_c false _)
      (cutFreeTestRay_c true _)).cutHomogeneous)
    (fun l b s hs => (parTestStars_cutFree l b s hs).cutHomogeneous)
    (fun v => (cutFreeTestStar_binary (cutFreeTestRay_c false v)
      (Or.inr (Or.inr (plainTerm_located v plainTerm_X)))).cutHomogeneous)
    (fun e _ => cutStar_cutHomogeneous e)
    h

/-- **The links of a test are absorbed links** (`RawConstellation.AbsorbedLinked`), with
`B = {±c}`, the cut stars' rays absorbed and `τ = g·X`. A link between two rays that are
not a cut star's joins `±c.p_v(g·X)` to `∓c.p_v(g·X)`, a renaming. A cut star's `−c.p_v(X)`
links only to `+c.p_v(g·X)`, whose colour-erased term is its own with `X` replaced by `g·X`;
and a cut star has only such rays. -/
theorem test?_absorbedLinked {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : Φ.AbsorbedLinked selectC (CutRay (n := n)) gX where
  rename_closed := cutRay_rename
  homogeneous := by
    obtain ⟨L, rfl, hL⟩ := test?_cutHomogeneous h
    intro i j hij r s hr
    subst hij
    cases r with
    | mk nr str hr' kr =>
        cases s with
        | mk ns sts hs' ks =>
            have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
              Option.some.inj (hr'.symm.trans hs')
            cases hst
            rcases hL _ (List.mem_of_getElem? hr') with hall | hnone
            · exact hall ks
            · exact absurd hr (hnone kr)
  renamed := by
    obtain ⟨L, rfl, hL⟩ := test?_cutTestRay h
    intro i j s s' hd hs hs'
    have hgX : ∀ {k : Nat} (t : IndexedRay (RawConstellation.ofList L) k),
        HasSelectedColour selectC t.value → ¬ CutRay (n := n) t.value →
          ∃ (b : Bool) (v : Fin n), t.value = coloured b (located v gX) := by
      intro k t ht hn
      rcases (ofList_cutTestRay hL t).of_selectC ht with h1 | ⟨v, h1⟩
      · exact h1
      · exact absurd (h1 ▸ cutRay_X v) hn
    obtain ⟨b, v, hv⟩ := hgX s hd.1 hs
    obtain ⟨b', v', hv'⟩ := hgX s' hd.2.1 hs'
    rw [hv, hv'] at hd
    obtain ⟨-, rfl⟩ := eq_not_of_dual_located hd
    refine ⟨VariablePermutation.identity, ?_⟩
    rw [hv, hv']
    exact (Term.rename_id _).symm
  absorbed := by
    obtain ⟨L, rfl, hL⟩ := test?_cutTestRay h
    intro i j s s' hd hs
    obtain ⟨v, hv⟩ : ∃ v : Fin n, s.value = coloured false (located v X) := by
      rcases (ofList_cutTestRay hL s).of_selectC hd.1 with ⟨b, w, h1⟩ | h1
      · exact absurd (h1 ▸ hs) (not_cutRay_gX b w)
      · exact h1
    obtain ⟨b', w, hw⟩ : ∃ (b' : Bool) (w : Fin n), s'.value = coloured b' (located w gX) := by
      rcases (ofList_cutTestRay hL s').of_selectC hd.2.1 with h1 | ⟨w, h1⟩
      · exact h1
      · rw [hv, h1] at hd
        exact absurd hd (not_dual_X_X v w)
    rw [hv, hw] at hd
    obtain ⟨hb', hwv⟩ := eq_not_of_dual_located hd
    refine ⟨by rw [hw]; exact not_cutRay_gX b' w, VariablePermutation.identity, ?_⟩
    rw [hv, hw, hwv, hb']
    have key : Term.underlying (coloured (!false) (located v gX)) =
        Term.subst (fun _ => gX) (Term.underlying (coloured false (located v X))) := by
      change Term.app (.plain Colour.c.symbol)
          (fun _ => Term.app (.plain (6 + 2 * v.val)) (fun _ => Term.underlying gX)) =
        Term.app (.plain Colour.c.symbol) (fun _ => Term.app (.plain (6 + 2 * v.val)) (fun _ => gX))
      rw [PlainTerm.underlying_eq plainTerm_gX]
    exact key.trans (Term.rename_id _).symm

/-- **Every diagram over a test is correct** for `{±c}`, cuts allowed. -/
theorem test?_diagramsCorrect {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : Φ.DiagramsCorrect selectC :=
  (test?_absorbedLinked h).diagramsCorrect

/-- **H1′ for a test, cuts allowed** (`RawConstellation.RenamesSelected`, #197), with
`A = {±t}` and `B = {±c}`: executing a test for `c` only renames its `t`-rays. A cut
star's variable is instantiated, but it has no `t`-ray. -/
theorem test?_renamesSelected_withCuts {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : Φ.RenamesSelected selectT selectC :=
  (test?_absorbedLinked h).renamesSelected (test?_selectedAtMostOneVariable selectT h)
    fun _ ht => ht.not_selectT

/-- **H2 for a test, cuts allowed** (`RawConstellation.Normalising`): every star of the test
of a well-formed proof-structure lies in a correct saturated class for `{±c}`. -/
theorem test?_normalising_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) : Φ.Normalising selectC :=
  let ⟨_, hN⟩ := test?_supportBelow h
  (test?_absorbedLinked h).normalising hN (test?_uniquePartners_withCuts hwf h)

/-- Colour-erased `c`-rays at one position, one a renaming of the other, have their
arguments renamed alike. -/
private theorem underlying_located_rename {b b' : Bool} {v v' : Fin n} {t t' : Term signature}
    {f : Nat → Nat}
    (h : Term.underlying (coloured b (located v t)) =
      Term.rename f (Term.underlying (coloured b' (located v' t')))) :
    Term.underlying t = Term.rename f (Term.underlying t') := by
  change Term.app (.plain Colour.c.symbol)
      (fun _ => Term.app (.plain (6 + 2 * v.val)) (fun _ => Term.underlying t)) =
    Term.app (.plain Colour.c.symbol)
      (fun _ => Term.app (.plain (6 + 2 * v'.val)) (fun _ => Term.rename f (Term.underlying t')))
    at h
  injection h with _ h₁
  have h₂ := congrFun h₁ ⟨0, Nat.zero_lt_one⟩
  have hv : v = v' := by
    injection h₂ with h₃
    injection h₃ with h₄
    exact Fin.ext (by omega)
  subst hv
  injection h₂ with _ h₃
  exact congrFun h₃ ⟨0, by
    change 0 < signature.arity (6 + 2 * v.val)
    rw [signature_arity_position]
    exact Nat.zero_lt_one⟩

/-- **A test with a cut is not renaming-linked** (#199's `RawConstellation.RenamingLinked`
fails): the cut star's `−c.p_u(X)` is linked to `+c.p_u(g·X)`, and no renaming turns `X`
into `g·X`. So the cut-free route to H1′ and H2 (#201, #202) does not apply. -/
theorem test?_not_renamingLinked (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) {e : Edge n}
    (he : e ∈ p.cuts) : ¬ Φ.RenamingLinked selectC := by
  intro hlink
  obtain ⟨hlen, atoms, hatoms, rfl⟩ := test?_stars h
  change (RawConstellation.ofList (testStars p choices atoms)).RenamingLinked selectC at hlink
  have hmem : cutStar e ∈ testStars p choices atoms := by
    unfold testStars
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
  let r : IndexedRay (RawConstellation.ofList (testStars p choices atoms)) j :=
    ⟨2, (cutStar e).2, hj, ⟨0, by decide⟩⟩
  have hr : r.value = coloured false (located e.1 X) := rfl
  have hlive : e.1 ∈ p.live := ((wellFormed_iff p).mp hwf).2.2.2.1 e he |>.1
  have hpos : (true, e.1) ∈ testKeyList (n := n) (testStars p choices atoms) :=
    List.count_pos_iff.mp (by rw [count_testKeyList_test_live hwf hlen hatoms hlive]; decide)
  obtain ⟨k, s, hs⟩ := ofList_testKey_exists hpos
  have hsv : s.value = coloured true (located e.1 gX) := by
    rcases testKey_eq_some hs with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (by simp)
  have hd : Dual selectC r.value s.value := by
    rw [hr, hsv]
    exact dual_X_c e.1
  obtain ⟨π, hπ⟩ := hlink r s hd
  rw [hr, hsv] at hπ
  have h1 := underlying_located_rename hπ
  rw [PlainTerm.underlying_eq plainTerm_gX] at h1
  exact gX_ne_var _ h1

/-! ## Lemma 5.2's identity for a test against its vehicle, as sets, cuts allowed -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for a test against its vehicle, as sets, cuts allowed**: for a
well-formed proof-structure, its test `Φ` for a switching and the vehicle
`Ψ = +t.Φ^ax_S`, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries. #201's
route, #195 with `A = {±t}` and `B = {±c}`, with H1′ and H2 from the absorbed links. -/
theorem test_vehicle_entries_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT :=
  test_vehicle_entries_of_renamesSelected hMGU hΦ hΨ (test?_renamesSelected_withCuts hΦ)
    (test?_normalising_withCuts hwf hΦ)

/-- **So `Φ ⊥₁ Ψ` exactly when `Ex(Φ) ⊥₁ Ψ`**, ⊥₁ read on the sets of entries, cuts
allowed. -/
theorem test_vehicle_oneEntry_iff_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    SingleEntry (rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT) := by
  rw [test_vehicle_entries_withCuts hMGU hwf hΦ hΨ]

/-- **Lemma 5.2 for `⊥^fin`, on sets of entries, for a test against its vehicle**, cuts
allowed (#204's `test_vehicle_orthogonalFin_iff`). -/
theorem test_vehicle_orthogonalFin_iff_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFin hMGU selectCT Φ Ψ ↔
      OrthogonalFin hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ := by
  unfold OrthogonalFin
  rw [test_vehicle_entries_withCuts hMGU hwf hΦ hΨ]

/-- **Lemma 5.2 for `⊥^1`, on sets of entries, for a test against its vehicle**, cuts
allowed. -/
theorem test_vehicle_orthogonalOne_iff_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOne hMGU selectCT Φ Ψ ↔
      OrthogonalOne hMGU selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ := by
  unfold OrthogonalOne
  rw [test_vehicle_entries_withCuts hMGU hwf hΦ hΨ]

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^fin`, cuts
allowed. -/
theorem vehicle_test_orthogonalFin_iff_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFin hMGU selectCT Ψ Φ ↔
      OrthogonalFin hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalFin_comm hMGU selectCT Ψ Φ,
    orthogonalFin_comm hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalFin_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^1`, cuts allowed. -/
theorem vehicle_test_orthogonalOne_iff_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOne hMGU selectCT Ψ Φ ↔
      OrthogonalOne hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalOne_comm hMGU selectCT Ψ Φ,
    orthogonalOne_comm hMGU selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalOne_iff_withCuts hMGU hwf hΦ hΨ

end ProofStructure

end TranscendentalSyntax.MLL
