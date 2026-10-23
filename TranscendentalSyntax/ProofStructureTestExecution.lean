import TranscendentalSyntax.PartialExecutionRenaming
import TranscendentalSyntax.ProofStructureTests

/-!
# A test against its vehicle: Lemma 5.2's identity for Prop 5.9

ES2022 Prop 5.9's proof applies the invariance of orthogonality under execution
(Lemma 5.2) to the test `Φ_S^{test(ϕ)}` of a cut-free proof-structure (Def 4.27)
against the vehicle `+t.Φ^ax_S`, and to `Test(⊢ Γ)^ϕ ⊎ Φ` with adapters (Def 5.4,
Prop 5.7). Lemma 5.2 rests on `Ex(Ex(Φ) ⊎ Φ′) = Ex(Φ ⊎ Φ′)`, which fails as printed,
under Def 3.15's condition (#194). This module proves that identity for a test and
its vehicle, as sets of entries, given normalisation (H2) for the test:
- **The variables of a test.** Every ray of a test has the one variable `X`
  (`ProofStructure.test?_onlyX`), so at most one variable per ray, for any
  selection (`ProofStructure.test?_selectedAtMostOneVariable`).
- **Renaming links in a cut-free test.** Without cuts, every `c`-ray of a test is
  `±c.p_v(g·X)` (`ProofStructure.test?_cutFreeRay`), and two of them linked for
  `{±c}` have the same `p_v` (`located_eq_of_dual`), so their colour-erased terms
  are equal: the test is renaming-linked for `{±c}`
  (`ProofStructure.test?_renamingLinked`). With #199's condition, H1′ holds for the
  test with `A = {±t}` and `B = {±c}` (`ProofStructure.test?_renamesSelected`).
  Cuts break this: a cut star's ray `−c.p_u(X)` links to the test's `+c.p_u(g·X′)`,
  and `X` against `g·X′` is no renaming. The cut's own variable is instantiated
  there, which leaves the `t`-rays renamed, so H1′ still holds with cuts, by the
  absorbed links of `PartialExecutionAbsorption` (`ProofStructureTestCuts`); Prop 5.7
  and Prop 5.9 assume cut-free structures.
- **Complete switchings.** A switching with one choice per par link, as
  `ProofStructure.allChoices` lists them, gives a test as soon as every atom has an
  address (`ProofStructure.test?_complete`), and its par links give exactly two stars
  each (`ProofStructure.parStars_length`), as #198's review asked.
- **Lemma 5.2's identity, as sets.** For a cut-free proof-structure, its test `Φ`
  for a switching, the vehicle `Ψ = +t.Φ^ax_S`, and H2 for `Φ` and `{±c}`,
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, `Ex` executing for all
  colours `{±c} ∪ {±t}` (`ProofStructure.test_vehicle_entries`). The route is #195's
  `rayInjectiveExecutionEntries_expansion_disjointUnion` with `A = {±t}` and
  `B = {±c}`: the test is objective, its `t`-rays are negative, so `Ex(Φ)` and
  `Ex_c(Φ)` are equivalent presentations (#191), and the vehicle has no `c`-ray
  (#198). So `Φ ⊥₁ Ψ` holds exactly when `Ex(Φ) ⊥₁ Ψ` does, ⊥₁ read on the sets of
  entries (`ProofStructure.test_vehicle_oneEntry_iff`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for
cut-free proof-structures. The identity is of sets of entries; multiplicities and
⊥_R, which also involves `Roots`, are not covered. H2 for the test is a hypothesis
here; proving it, from the switched syntax forest, is the next step on #135, as are
Def 5.4's tests of a sequent and Prop 5.7's adapters.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## The variables of a test -/

/-- A term whose only variable is `X` (`0`). -/
def OnlyX (t : Term signature) : Prop := ∀ x, t.HasVar x → x = 0

theorem onlyX_X : OnlyX X := fun _ hx => hx.symm

theorem onlyX_app {h : Head signature} {args : Fin h.arity → Term signature}
    (hargs : ∀ i, OnlyX (args i)) : OnlyX (.app h args) :=
  fun x ⟨i, hi⟩ => hargs i x hi

theorem onlyX_gTerm : OnlyX gTerm := onlyX_app fun i => Fin.elim0 i

theorem onlyX_dot {t u : Term signature} (ht : OnlyX t) (hu : OnlyX u) : OnlyX (dot t u) :=
  onlyX_app fun i => by
    by_cases h : i.val = 0
    · simp only [h, ite_true]
      exact ht
    · simp only [h, ite_false]
      exact hu

theorem onlyX_gX : OnlyX gX := onlyX_dot onlyX_gTerm onlyX_X

theorem onlyX_branchTerm (b : Branch) : OnlyX (branchTerm b) := by
  cases b
  · exact onlyX_app fun i => Fin.elim0 i
  · exact onlyX_app fun i => Fin.elim0 i

theorem onlyX_pathTerm : ∀ π : List Branch, OnlyX (pathTerm π)
  | [] => onlyX_X
  | b :: bs => onlyX_dot (onlyX_branchTerm b) (onlyX_pathTerm bs)

theorem onlyX_located (v : Fin n) {t : Term signature} (ht : OnlyX t) : OnlyX (located v t) :=
  onlyX_app fun _ => ht

theorem onlyX_colouredWith (k : Colour) (b : Bool) {t : Term signature} (ht : OnlyX t) :
    OnlyX (colouredWith k b t) :=
  onlyX_app fun _ => ht

/-- A star whose rays have only the variable `X`. -/
def OnlyXStar (s : RawStar signature) : Prop := ∀ k, OnlyX (s.2 k)

theorem onlyXStar_binary {t u : Term signature} (ht : OnlyX t) (hu : OnlyX u) :
    OnlyXStar (binaryStar t u) := by
  intro k
  change OnlyX (if k.val = 0 then t else u)
  by_cases h : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    exact hu

theorem onlyXStar_unary {t : Term signature} (ht : OnlyX t) : OnlyXStar (unaryStar t) :=
  fun _ => ht

theorem onlyXStar_ternary {t u w : Term signature} (ht : OnlyX t) (hu : OnlyX u)
    (hw : OnlyX w) : OnlyXStar (ternaryStar t u w) := by
  intro k
  change OnlyX (if k.val = 0 then t else if k.val = 1 then u else w)
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0]
    by_cases h1 : k.val = 1
    · rw [ite_eq_left_iff.mpr fun h' => absurd h1 h']
      exact hu
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1]
      exact hw

/-- `±c.p_v(g·X)`, a ray with only the variable `X`. -/
theorem onlyX_cgX (b : Bool) (v : Fin n) : OnlyX (coloured b (located v gX)) :=
  onlyX_colouredWith .c b (onlyX_located v onlyX_gX)

namespace ProofStructure

/-- **What holds of every kind of star of a test holds of every star of it.** The
cut stars only matter when the structure has cuts. -/
theorem test?_forall {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} {P : RawStar signature → Prop}
    (hatom : ∀ v s, p.atomTestStar? v = some s → P s)
    (htensor : ∀ l : BinaryLink n, P (tensorTestStar l))
    (hpar : ∀ (l : BinaryLink n) (b : Bool), ∀ s ∈ parTestStars l b, P s)
    (hconcl : ∀ v : Fin n, P (conclusionTestStar v))
    (hcut : ∀ e ∈ p.cuts, P (cutStar e))
    (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧ ∀ s ∈ L, P s := by
  unfold test? at h
  split at h
  case isFalse => simp at h
  cases hm : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? with
  | none => simp [hm] at h
  | some atoms =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      refine ⟨_, h.symm, fun s hs => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hs
      rcases hs with (((hs | ⟨l, -, rfl⟩) | ⟨lc, -, hs⟩) | ⟨v, -, rfl⟩) | ⟨e, he, rfl⟩
      · obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hm s hs
        exact hatom v s hv
      · exact htensor l
      · exact hpar lc.1 lc.2 s hs
      · exact hconcl v
      · exact hcut e he

theorem atomTestStar?_onlyX {p : ProofStructure n} {v : Fin n} {s : RawStar signature}
    (h : p.atomTestStar? v = some s) : OnlyXStar s := by
  unfold atomTestStar? at h
  cases ha : p.address? v with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
          (colouredWith .c true (located v gX)) = s := by simpa [ha] using h
      subst h'
      exact onlyXStar_binary (onlyX_colouredWith .t false (onlyX_located c (onlyX_pathTerm π)))
        (onlyX_cgX true v)

theorem parTestStars_onlyX (l : BinaryLink n) (right : Bool) :
    ∀ s ∈ parTestStars l right, OnlyXStar s := by
  intro s hs
  unfold parTestStars at hs
  cases right
  · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact onlyXStar_binary (onlyX_cgX false _) (onlyX_cgX true _)
    · exact onlyXStar_unary (onlyX_cgX false _)
  · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact onlyXStar_unary (onlyX_cgX false _)
    · exact onlyXStar_binary (onlyX_cgX false _) (onlyX_cgX true _)

/-- **Every ray of a test has only the variable `X`.** -/
theorem test?_onlyX {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∀ {i : Nat} (r : IndexedRay Φ i), OnlyX r.value := by
  obtain ⟨L, rfl, hL⟩ := test?_forall (P := OnlyXStar) (fun _ _ hv => atomTestStar?_onlyX hv)
    (fun l => onlyXStar_ternary (onlyX_cgX false _) (onlyX_cgX false _) (onlyX_cgX true _))
    parTestStars_onlyX
    (fun v => onlyXStar_binary (onlyX_cgX false v) (onlyX_located v onlyX_X))
    (fun e _ => onlyXStar_binary (onlyX_colouredWith .c false (onlyX_located _ onlyX_X))
      (onlyX_colouredWith .c false (onlyX_located _ onlyX_X)))
    h
  intro i r
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  rw [hk]
  exact hL s hs k

/-- **So every ray of a test has at most one variable**, whatever the selection. -/
theorem test?_selectedAtMostOneVariable {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (A : Bool → Nat → Prop) (h : p.test? choices = some Φ) :
    Φ.SelectedAtMostOneVariable A :=
  fun r _ x y hx hy => (test?_onlyX h r x hx).trans (test?_onlyX h r y hy).symm

end ProofStructure

/-! ## Renaming links in a cut-free test -/

/-- **A ray of a cut-free test** (Def 4.27): `−t` applied to a plain term, `±c.p_v(g·X)`,
or a plain term. -/
def CutFreeTestRay (r : Term signature) : Prop :=
  (∃ a, PlainTerm a ∧ r = colouredWith .t false a) ∨
    (∃ (b : Bool) (v : Fin n), r = coloured b (located v gX)) ∨ PlainTerm r

/-- A star of a cut-free test. -/
def CutFreeTestStar (s : RawStar signature) : Prop := ∀ k, CutFreeTestRay (n := n) (s.2 k)

theorem cutFreeTestStar_binary {t u : Term signature} (ht : CutFreeTestRay (n := n) t)
    (hu : CutFreeTestRay (n := n) u) : CutFreeTestStar (n := n) (binaryStar t u) := by
  intro k
  change CutFreeTestRay (if k.val = 0 then t else u)
  by_cases h : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    exact hu

theorem cutFreeTestStar_unary {t : Term signature} (ht : CutFreeTestRay (n := n) t) :
    CutFreeTestStar (n := n) (unaryStar t) :=
  fun _ => ht

theorem cutFreeTestStar_ternary {t u w : Term signature} (ht : CutFreeTestRay (n := n) t)
    (hu : CutFreeTestRay (n := n) u) (hw : CutFreeTestRay (n := n) w) :
    CutFreeTestStar (n := n) (ternaryStar t u w) := by
  intro k
  change CutFreeTestRay (if k.val = 0 then t else if k.val = 1 then u else w)
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0]
    by_cases h1 : k.val = 1
    · rw [ite_eq_left_iff.mpr fun h' => absurd h1 h']
      exact hu
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1]
      exact hw

theorem cutFreeTestRay_c (b : Bool) (v : Fin n) :
    CutFreeTestRay (n := n) (coloured b (located v gX)) :=
  Or.inr (Or.inl ⟨b, v, rfl⟩)

/-- A ray of a cut-free test with a colour in `{±c}` is `±c.p_v(g·X)`. -/
theorem CutFreeTestRay.of_selectC {r : Term signature} (hr : CutFreeTestRay (n := n) r)
    (hc : HasSelectedColour selectC r) : ∃ (b : Bool) (v : Fin n), r = coloured b (located v gX) := by
  rcases hr with ⟨a, ha, rfl⟩ | h | hp
  · rcases hc with hc | ⟨_, hi⟩
    · change Colour.t.symbol = Colour.c.symbol at hc
      exact absurd hc (by decide)
    · exact absurd hi (PlainTerm.not_hasSelectedColour ha)
  · exact h
  · exact absurd hc (PlainTerm.not_hasSelectedColour hp)

/-- The symbol right under the head of a term, when the head has an argument. -/
private def innerSymbol : Term signature → Nat
  | .var _ => 0
  | .app h args =>
      if hpos : 0 < h.arity then
        match args ⟨0, hpos⟩ with
        | .var _ => 0
        | .app h' _ => h'.underlying
      else 0

/-- **Two `c`-rays of a cut-free test linked for `{±c}` are at one position**: a
link unifies `p_v(g·X)` with `p_u(g·X′)`, so `v = u`. -/
theorem located_eq_of_dual {b b' : Bool} {v v' : Fin n}
    (h : Dual selectC (coloured b (located v gX)) (coloured b' (located v' gX))) : v = v' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have h' := congrArg innerSymbol hθ
  change 6 + 2 * v.val = 6 + 2 * v'.val at h'
  exact Fin.ext (by omega)

namespace ProofStructure

theorem atomTestStar?_cutFree {p : ProofStructure n} {v : Fin n} {s : RawStar signature}
    (h : p.atomTestStar? v = some s) : CutFreeTestStar (n := n) s := by
  unfold atomTestStar? at h
  cases ha : p.address? v with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
          (colouredWith .c true (located v gX)) = s := by simpa [ha] using h
      subst h'
      exact cutFreeTestStar_binary
        (Or.inl ⟨_, plainTerm_located c (plainTerm_pathTerm π), rfl⟩)
        (cutFreeTestRay_c true v)

theorem parTestStars_cutFree (l : BinaryLink n) (right : Bool) :
    ∀ s ∈ parTestStars l right, CutFreeTestStar (n := n) s := by
  intro s hs
  unfold parTestStars at hs
  cases right
  · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact cutFreeTestStar_binary (cutFreeTestRay_c false _) (cutFreeTestRay_c true _)
    · exact cutFreeTestStar_unary (cutFreeTestRay_c false _)
  · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact cutFreeTestStar_unary (cutFreeTestRay_c false _)
    · exact cutFreeTestStar_binary (cutFreeTestRay_c false _) (cutFreeTestRay_c true _)

/-- **Every ray of a cut-free test** is `−t` applied to a plain term, `±c.p_v(g·X)`, or
plain. -/
theorem test?_cutFreeRay {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (hcut : p.cuts = []) (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ s ∈ L, CutFreeTestStar (n := n) s :=
  test?_forall (fun _ _ hv => atomTestStar?_cutFree hv)
    (fun l => cutFreeTestStar_ternary (cutFreeTestRay_c false _) (cutFreeTestRay_c false _)
      (cutFreeTestRay_c true _))
    parTestStars_cutFree
    (fun v => cutFreeTestStar_binary (cutFreeTestRay_c false v)
      (Or.inr (Or.inr (plainTerm_located v plainTerm_X))))
    (fun e he => by simp [hcut] at he)
    h

/-- **A cut-free test is renaming-linked for `{±c}`**: two of its rays linked for
`{±c}` are `±c.p_v(g·X)` at one `v`, whose colour-erased terms are equal. -/
theorem test?_renamingLinked {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (hcut : p.cuts = []) (h : p.test? choices = some Φ) :
    Φ.RenamingLinked selectC := by
  obtain ⟨L, rfl, hL⟩ := test?_cutFreeRay hcut h
  intro i j s s' hd
  obtain ⟨st, hst, k, hk⟩ := RawConstellation.ofList_ray s
  obtain ⟨st', hst', k', hk'⟩ := RawConstellation.ofList_ray s'
  have hs : CutFreeTestRay (n := n) s.value := hk ▸ hL st hst k
  have hs' : CutFreeTestRay (n := n) s'.value := hk' ▸ hL st' hst' k'
  obtain ⟨b, v, hv⟩ := hs.of_selectC hd.1
  obtain ⟨b', v', hv'⟩ := hs'.of_selectC hd.2.1
  rw [hv, hv'] at hd
  have hvv : v = v' := located_eq_of_dual hd
  refine ⟨VariablePermutation.identity, ?_⟩
  rw [hv, hv', ← hvv]
  exact (Term.rename_id _).symm

/-- **H1′ for a cut-free test** (`RawConstellation.RenamesSelected`, #197), with
`A = {±t}` and `B = {±c}`: executing a test for `c` only renames its `t`-rays, by
#199's renaming links (`RawConstellation.RenamingLinked.renamesSelected`). -/
theorem test?_renamesSelected {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (hcut : p.cuts = []) (h : p.test? choices = some Φ) :
    Φ.RenamesSelected selectT selectC :=
  RawConstellation.RenamingLinked.renamesSelected (test?_renamingLinked hcut h)
    (test?_selectedAtMostOneVariable selectT h)

end ProofStructure

/-! ## Complete switchings -/

namespace ProofStructure

/-- **A switching with one choice per par link gives the test of Def 4.27**, when
every atom has an address. -/
theorem test?_eq_some {p : ProofStructure n} {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms) :
    p.test? choices = some (RawConstellation.ofList (atoms ++ p.tensors.map tensorTestStar ++
      (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ++
      p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar)) := by
  unfold test?
  simp [hlen, hatoms]

/-- A par link gives two stars, whichever way it is switched. -/
theorem parTestStars_length (l : BinaryLink n) (b : Bool) : (parTestStars l b).length = 2 := by
  cases b <;> rfl

/-- **The par links of a switching with one choice each give two stars each.** -/
theorem parStars_length : ∀ (ls : List (BinaryLink n)) (cs : List Bool),
    cs.length = ls.length →
      ((ls.zip cs).flatMap (fun lc => parTestStars lc.1 lc.2)).length = 2 * ls.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | l :: ls, c :: cs, h => by
      have h' : cs.length = ls.length := by simpa using h
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, parTestStars_length,
        parStars_length ls cs h', List.length_cons]
      omega

/-- Every switching that `allChoices` lists has one choice per par link. -/
theorem length_of_mem_allChoices : ∀ {k : Nat} {c : List Bool}, c ∈ allChoices k → c.length = k
  | 0, c, h => by
      simp only [allChoices, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      rfl
  | k + 1, c, h => by
      simp only [allChoices, List.mem_append, List.mem_map] at h
      rcases h with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
        simp [length_of_mem_allChoices hc']

/-- **Every complete switching gives a test** (#198's review): for each switching
that `allChoices` lists, `test?` is the constellation of Def 4.27's stars when every
atom has an address, and its par links give exactly two stars each. -/
theorem test?_complete {p : ProofStructure n} {choices : List Bool}
    {atoms : List (RawStar signature)} (hc : choices ∈ allChoices p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms) :
    p.test? choices = some (RawConstellation.ofList (atoms ++ p.tensors.map tensorTestStar ++
        (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ++
        p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar)) ∧
      ((p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2)).length =
        2 * p.pars.length :=
  ⟨test?_eq_some (length_of_mem_allChoices hc) hatoms,
    parStars_length p.pars choices (length_of_mem_allChoices hc)⟩

end ProofStructure

/-! ## Lemma 5.2's identity for a test against its vehicle -/

/-- **All the colours of a test and its vehicle**, `{±c} ∪ {±t}`: the execution of
Lemma 5.2. -/
def selectCT : Bool → Nat → Prop := fun b f => selectC b f ∨ selectT b f

/-- **⊥₁ read on the set of entries** (ES2022 Def 5.1's `|Ex(Φ₁ ⊎ Φ₂)| = 1`, counting
equal entries once): the set has exactly one element. -/
def OneEntry (E : UnorderedAlphaStar signature → Prop) : Prop := ∃ s, ∀ s', E s' ↔ s' = s

namespace ProofStructure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for a test against its vehicle, as sets** (ES2022 Prop 5.9's
use of Lemma 5.2): for a cut-free proof-structure, its test `Φ` for a switching, the
vehicle `Ψ = +t.Φ^ax_S` and H2 for `Φ` and `{±c}`, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have
the same set of entries, `Ex` executing for `{±c} ∪ {±t}`. By #195 with `A = {±t}` and
`B = {±c}` (H1′ from `test?_renamesSelected`, no `c`-ray in the vehicle), and #191:
`Ex(Φ)` and `Ex_c(Φ)` are equivalent presentations, as nothing links for `t` inside the
test. -/
theorem test_vehicle_entries {p : ProofStructure n} {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hnorm : Φ.Normalising selectC) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT := by
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  have h195 := rayInjectiveExecutionEntries_expansion_disjointUnion hMGU (test?_objective hΦ)
    (vehicleWith?_objective hΨ) selectT_opClosed selectC_opClosed
    (fun b f ht hc => selectC_selectT_disjoint b f hc ht) (test?_renamesSelected hcut hΦ) hnorm
    (testVehicle?_noSelectedRay hΨ)
  rw [hswap] at h195
  exact (rayInjectiveExecutionEntries_presentationEquiv hMGU
    ((rayInjectiveExecutionRaw_reselect hMGU (test?_sameLinks hΦ)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ))).trans h195

/-- **So `Φ ⊥₁ Ψ` exactly when `Ex(Φ) ⊥₁ Ψ`**, ⊥₁ read on the sets of entries
(`OneEntry`): Lemma 5.2 for ⊥₁ in Prop 5.9's instance, under the hypotheses of
`test_vehicle_entries`. -/
theorem test_vehicle_oneEntry_iff {p : ProofStructure n} {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hnorm : Φ.Normalising selectC) :
    OneEntry (rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT) ↔
      OneEntry (rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT) := by
  rw [test_vehicle_entries hMGU hcut hΦ hΨ hnorm]

end ProofStructure

end TranscendentalSyntax.MLL
