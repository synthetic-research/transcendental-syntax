import TranscendentalSyntax.Orthogonality
import TranscendentalSyntax.PartialExecutionRenaming
import TranscendentalSyntax.ProofStructureTests

/-!
# A test against its vehicle: its rays, and Lemma 5.2's identity for Prop 5.9

ES2022 Prop 5.9's proof applies the invariance of orthogonality under execution
(Lemma 5.2) to the test `Φ_S^{test(ϕ)}` of a cut-free proof-structure (Def 4.27)
against the vehicle `+t.Φ^ax_S`, and to `Test(⊢ Γ)^ϕ ⊎ Φ` with adapters (Def 5.4,
Prop 5.7). Lemma 5.2 rests on `Ex(Ex(Φ) ⊎ Φ′) = Ex(Φ ⊎ Φ′)`, which fails as printed,
under Def 3.15's condition (#194). This module describes the rays of a test and their
links, with or without cuts, and proves that identity for a test and its vehicle, as sets
of entries, given H1′ and normalisation (H2) for the test:
- **The variables of a test.** Every ray of a test has the one variable `X`
  (`ProofStructure.test?_onlyX`), so at most one variable per ray, for any
  selection (`ProofStructure.test?_selectedAtMostOneVariable`).
- **Terms and links.** `±c.t` determines its sign and `t`, and `p_v(t)` determines `v` and
  `t` (`coloured_inj`, `located_injective`). Two `c`-rays linked for `{±c}` have opposite
  signs and one position, whatever lies under `p_v` (`eq_not_of_dual_located`):
  `±c.p_v(g·X)` is linked to `∓c.p_v(g·X)` (`dual_c`), `+c.p_v(g·X)` to a cut star's
  `−c.p_v(X)` (`dual_c_X`), and no two cut stars' rays are linked (`not_dual_X_X`).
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
- **The rays of a test with cuts.** A ray of a test is `−t` applied to a plain term,
  `±c.p_v(g·X)`, a cut star's `−c.p_v(X)`, or plain (`ProofStructure.test?_cutTestRay`). A
  cut star's ray `−c.p_v(x)` (`CutRay`) is no ray of a cut-free test
  (`CutFreeTestRay.not_cutRay`) and no ray of the vehicle
  (`ProofStructure.testVehicle?_not_cutRay`).
- **Complete switchings.** A switching with one choice per par link, as
  `ProofStructure.allChoices` lists them, gives a test as soon as every atom has an
  address (`ProofStructure.test?_complete`), and its par links give exactly two stars
  each (`ProofStructure.parStars_length`), as #198's review asked.
- **Lemma 5.2's identity, as sets.** For a test `Φ` of a proof-structure, the vehicle
  `Ψ = +t.Φ^ax_S`, H1′ for `Φ` with `A = {±t}` and `B = {±c}`, and H2 for `Φ` and `{±c}`,
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, `Ex` executing for all
  colours `{±c} ∪ {±t}` (`ProofStructure.test_vehicle_entries_of_renamesSelected`). The
  route is #195's `rayInjectiveExecutionEntries_expansion_disjointUnion`: the test is
  objective, its `t`-rays are negative, so `Ex(Φ)` and `Ex_c(Φ)` are equivalent
  presentations (#191), and the vehicle has no `c`-ray (#198). For a cut-free structure,
  H1′ comes from the renaming links (`ProofStructure.test_vehicle_entries`), and `Φ ⊥₁ Ψ`
  holds exactly when `Ex(Φ) ⊥₁ Ψ` does, ⊥₁ read on the sets of entries
  (`ProofStructure.test_vehicle_oneEntry_iff`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The identity is
of sets of entries; multiplicities and ⊥_R, which also involves `Roots`, are not covered. H2
for the test is a hypothesis here: `ProofStructureTestNormalisation` proves it for
well-formed cut-free structures, and `ProofStructureTestCuts`, with H1′, for well-formed
structures with cuts.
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

/-! ## Terms -/

/-- **`±c.t` determines its sign and `t`.** -/
theorem coloured_inj {b b' : Bool} {t t' : Term signature} (h : coloured b t = coloured b' t') :
    b = b' ∧ t = t' := by
  unfold coloured colouredWith at h
  injection h with h₁ h₂
  injection h₁ with hb
  exact ⟨hb, congrFun h₂ ⟨0, Nat.zero_lt_one⟩⟩

/-- `p_v` is unary. -/
theorem signature_arity_position (k : Nat) : signature.arity (6 + 2 * k) = 1 := by
  change (if 6 + 2 * k = 1 then 2 else if 6 + 2 * k = 2 ∨ 6 + 2 * k = 3 ∨ 6 + 2 * k = 5 then 0
    else 1) = 1
  split
  · omega
  · split
    · omega
    · rfl

/-- **`p_v(t)` determines `v` and `t`.** -/
theorem located_injective {v v' : Fin n} {t t' : Term signature}
    (h : located v t = located v' t') :
    v = v' ∧ t = t' := by
  have hv : v = v' := by
    unfold located at h
    injection h with h₁
    injection h₁ with hv
    exact Fin.ext (by omega)
  subst hv
  refine ⟨rfl, ?_⟩
  unfold located at h
  injection h with _ h₂
  exact congrFun h₂ ⟨0, by
    change 0 < signature.arity (6 + 2 * v.val)
    rw [signature_arity_position]
    exact Nat.zero_lt_one⟩

/-- **`±c.p_v(g·X)` determines its sign and its position.** -/
theorem coloured_located_inj {b b' : Bool} {v v' : Fin n}
    (h : coloured b (located v gX) = coloured b' (located v' gX)) : b = b' ∧ v = v' :=
  ⟨(coloured_inj h).1, (located_injective (coloured_inj h).2).1⟩

/-- `g·X` is not a variable. -/
theorem gX_ne_var (x : Nat) : gX ≠ .var x := by
  unfold gX dot
  intro h
  cases h

/-- `g` is closed. -/
theorem subst_gTerm (μ : Nat → Term signature) : Term.subst μ gTerm = gTerm := by
  unfold gTerm
  change Term.app (.plain 5) (fun i => Term.subst μ (Fin.elim0 i)) = Term.app (.plain 5) Fin.elim0
  exact congrArg (Term.app (.plain 5)) (funext fun i => Fin.elim0 i)

/-- **A substitution reaches `g·X` at `X`.** -/
theorem subst_gX (μ : Nat → Term signature) : Term.subst μ gX = dot gTerm (μ 0) := by
  unfold gX dot
  change Term.app (.plain 1) (fun i => Term.subst μ (if i.val = 0 then gTerm else X)) =
    Term.app (.plain 1) (fun i => if i.val = 0 then gTerm else μ 0)
  refine congrArg (Term.app (.plain 1)) (funext fun i => ?_)
  by_cases h : i.val = 0
  · simp only [h, ite_true]
    exact subst_gTerm μ
  · simp only [h, ite_false]
    rfl

/-! ## Links between the `c`-rays of a test -/

/-- **Two `c`-rays linked for `{±c}` have opposite signs and one position**, whatever lies
under `p_v`. -/
theorem eq_not_of_dual_located {b b' : Bool} {v v' : Fin n} {t t' : Term signature}
    (h : Dual selectC (coloured b (located v t)) (coloured b' (located v' t'))) :
    b' = !b ∧ v' = v := by
  obtain ⟨-, -, θ, hθ⟩ := h
  change Term.app (.colour b Colour.c.symbol Colour.c.colourable)
      (fun _ => Term.subst θ (Term.rename (fun x => 2 * x) (located v t))) =
    Term.app (.colour (!b') Colour.c.symbol Colour.c.colourable)
      (fun _ => Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) (located v' t'))))
    at hθ
  injection hθ with hhead hargs
  injection hhead with hb
  have hl := congrFun hargs ⟨0, Nat.zero_lt_one⟩
  change Term.app (.plain (6 + 2 * v.val)) _ = Term.app (.plain (6 + 2 * v'.val)) _ at hl
  injection hl with hp
  injection hp with hv
  refine ⟨?_, Fin.ext (by omega)⟩
  cases b <;> cases b' <;> simp_all

/-- **`±c.p_v(g·X)` and `∓c.p_v(g·X)` are linked for `{±c}`**, by the unifier sending
both variables to `X`. -/
theorem dual_c (b : Bool) (v : Fin n) :
    Dual selectC (coloured b (located v gX)) (coloured (!b) (located v gX)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun _ => X, ?_⟩
  show coloured b (located v (Term.subst (fun _ => X) (Term.rename (fun x => 2 * x) gX))) =
    coloured (!!b) (located v (Term.subst (fun _ => X)
      (Term.opposite (Term.rename (fun x => 2 * x + 1) gX))))
  rw [Bool.not_not, PlainTerm.opposite_eq (PlainTerm.rename _ plainTerm_gX),
    Term.subst_rename, Term.subst_rename]

/-- **Two `c`-rays `±c.p_v(g·X)` linked for `{±c}` have opposite signs and one position**:
the case `t = t′ = g·X` of `eq_not_of_dual_located`. -/
theorem eq_not_of_dual_c {b b' : Bool} {v v' : Fin n}
    (h : Dual selectC (coloured b (located v gX)) (coloured b' (located v' gX))) :
    b' = !b ∧ v' = v :=
  eq_not_of_dual_located h

/-- **Two `c`-rays of a cut-free test linked for `{±c}` are at one position**: a
link unifies `p_v(g·X)` with `p_u(g·X′)`, so `v = u`. -/
theorem located_eq_of_dual {b b' : Bool} {v v' : Fin n}
    (h : Dual selectC (coloured b (located v gX)) (coloured b' (located v' gX))) : v = v' :=
  (eq_not_of_dual_located h).2.symm

/-- **`+c.p_v(g·X)` and a cut star's `−c.p_v(X)` are linked for `{±c}`**, by the unifier
sending the cut star's variable to `g·X`. -/
theorem dual_c_X (v : Fin n) :
    Dual selectC (coloured true (located v gX)) (coloured false (located v X)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 1 then gX else X, ?_⟩
  have h : Term.subst (fun x => if x = 1 then gX else X) (Term.rename (fun x => 2 * x) gX) =
      gX := by
    rw [Term.subst_rename, subst_gX]
    rfl
  change coloured true (located v
      (Term.subst (fun x => if x = 1 then gX else X) (Term.rename (fun x => 2 * x) gX))) =
    coloured true (located v gX)
  rw [h]

/-- **And the other way round.** -/
theorem dual_X_c (v : Fin n) :
    Dual selectC (coloured false (located v X)) (coloured true (located v gX)) :=
  (dual_c_X v).symm

/-- **Two cut stars' rays are never linked**: both are negative. -/
theorem not_dual_X_X (v v' : Fin n) :
    ¬ Dual selectC (coloured false (located v X)) (coloured false (located v' X)) := fun h =>
  absurd (eq_not_of_dual_located h).1 (by decide)

/-- `±c.p_v(g·X)` is not a cut star's ray. -/
theorem coloured_gX_ne_X {b : Bool} {v w : Fin n} :
    coloured b (located v gX) ≠ coloured false (located w X) := fun h =>
  gX_ne_var 0 (located_injective (coloured_inj h).2).2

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

/-! ## The rays of a test with cuts -/

/-- **A ray of a test**, cuts allowed (ES2022 Def 4.27): a ray of a cut-free test
(`CutFreeTestRay`), or a cut star's `−c.p_v(X)`. -/
def CutTestRay (r : Term signature) : Prop :=
  CutFreeTestRay (n := n) r ∨ ∃ v : Fin n, r = coloured false (located v X)

/-- A star of a test, cuts allowed. -/
def CutTestStar (s : RawStar signature) : Prop := ∀ k, CutTestRay (n := n) (s.2 k)

theorem CutFreeTestStar.cutTestStar {s : RawStar signature} (h : CutFreeTestStar (n := n) s) :
    CutTestStar (n := n) s :=
  fun k => Or.inl (h k)

theorem cutStar_cutTestStar (e : Edge n) : CutTestStar (n := n) (ProofStructure.cutStar e) := by
  intro k
  change CutTestRay (if k.val = 0 then coloured false (located e.1 X)
    else coloured false (located e.2 X))
  by_cases h : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
    exact Or.inr ⟨e.1, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    exact Or.inr ⟨e.2, rfl⟩

namespace ProofStructure

/-- **Every ray of a test** is `−t` applied to a plain term, `±c.p_v(g·X)`, a cut star's
`−c.p_v(X)`, or plain. -/
theorem test?_cutTestRay {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ s ∈ L, CutTestStar (n := n) s :=
  test?_forall (fun _ _ hv => (atomTestStar?_cutFree hv).cutTestStar)
    (fun _ => (cutFreeTestStar_ternary (cutFreeTestRay_c false _) (cutFreeTestRay_c false _)
      (cutFreeTestRay_c true _)).cutTestStar)
    (fun l b s hs => (parTestStars_cutFree l b s hs).cutTestStar)
    (fun v => (cutFreeTestStar_binary (cutFreeTestRay_c false v)
      (Or.inr (Or.inr (plainTerm_located v plainTerm_X)))).cutTestStar)
    (fun e _ => cutStar_cutTestStar e)
    h

end ProofStructure

/-- A ray of a test with a colour in `{±c}` is `±c.p_v(g·X)` or a cut star's `−c.p_v(X)`. -/
theorem CutTestRay.of_selectC {r : Term signature} (hr : CutTestRay (n := n) r)
    (hc : HasSelectedColour selectC r) :
    (∃ (b : Bool) (v : Fin n), r = coloured b (located v gX)) ∨
      ∃ v : Fin n, r = coloured false (located v X) := by
  rcases hr with hr | h
  · exact Or.inl (hr.of_selectC hc)
  · exact Or.inr h

/-- **A ray of the constellation of a list of stars of tests is a ray of a test**, cuts
allowed. -/
theorem ofList_cutTestRay {L : List (RawStar signature)} (hL : ∀ s ∈ L, CutTestStar (n := n) s)
    {j : Nat} (s : IndexedRay (RawConstellation.ofList L) j) : CutTestRay (n := n) s.value := by
  obtain ⟨st, hst, k, hk⟩ := RawConstellation.ofList_ray s
  rw [hk]
  exact hL st hst k

/-- **A cut star's ray**, `−c.p_v(x)` for a variable `x`: the absorbed rays of a test. -/
def CutRay (t : Term signature) : Prop :=
  ∃ (v : Fin n) (x : Nat), t = coloured false (located v (.var x))

theorem cutRay_rename (π : VariablePermutation) (t : Term signature) (h : CutRay (n := n) t) :
    CutRay (n := n) (Term.rename π.forward t) := by
  obtain ⟨v, x, rfl⟩ := h
  exact ⟨v, π.forward x, rfl⟩

theorem cutRay_X (v : Fin n) : CutRay (n := n) (coloured false (located v X)) := ⟨v, 0, rfl⟩

/-- `±c.p_v(g·X)` is not a cut star's ray. -/
theorem not_cutRay_gX (b : Bool) (v : Fin n) : ¬ CutRay (n := n) (coloured b (located v gX)) := by
  rintro ⟨w, x, h⟩
  exact gX_ne_var x (located_injective (coloured_inj h).2).2

/-- **A cut star's ray has no colour in `{±t}`.** -/
theorem CutRay.not_selectT {t : Term signature} (h : CutRay (n := n) t) :
    ¬ HasSelectedColour selectT t := by
  obtain ⟨v, x, rfl⟩ := h
  rintro (hc | ⟨_, hi⟩)
  · change Colour.c.symbol = Colour.t.symbol at hc
    exact absurd hc (by decide)
  · exact PlainTerm.not_hasSelectedColour (plainTerm_located v (.var x)) hi

/-- **No ray of a cut-free test is a cut star's ray.** -/
theorem CutFreeTestRay.not_cutRay {r : Term signature} (hr : CutFreeTestRay (n := n) r) :
    ¬ CutRay (n := n) r := by
  rintro ⟨v, x, rfl⟩
  rcases hr with ⟨a, _, ha⟩ | ⟨b, w, hw⟩ | hp
  · unfold coloured colouredWith at ha
    injection ha with h₁
    injection h₁ with _ hf
    exact absurd hf (by decide)
  · exact gX_ne_var x (located_injective (coloured_inj hw).2).2.symm
  · cases hp

namespace ProofStructure

/-- **No ray of the vehicle is a cut star's ray**: its rays are `+t`-rays. -/
theorem testVehicle?_not_cutRay {p : ProofStructure n} {Ψ : RawConstellation signature}
    (hΨ : p.testVehicle? = some Ψ)    {i : Nat} (r : IndexedRay Ψ i) : ¬ CutRay (n := n) r.value := by
  obtain ⟨a, _, hr⟩ := vehicleWith?_rays hΨ r
  rintro ⟨v, x, hx⟩
  rw [hr] at hx
  unfold coloured colouredWith at hx
  injection hx with h₁
  injection h₁ with hb
  exact absurd hb (by decide)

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

namespace ProofStructure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for a test against its vehicle, as sets, given H1′ and H2**: for
a test `Φ` of a proof-structure, the vehicle `Ψ = +t.Φ^ax_S`, H1′ for `Φ` with `A = {±t}`
and `B = {±c}`, and H2 for `Φ` and `{±c}`, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set
of entries, `Ex` executing for `{±c} ∪ {±t}`. By #195 (no `c`-ray in the vehicle), and #191:
`Ex(Φ)` and `Ex_c(Φ)` are equivalent presentations, as nothing links for `t` inside the
test. -/
theorem test_vehicle_entries_of_renamesSelected {p : ProofStructure n} {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hren : Φ.RenamesSelected selectT selectC)
    (hnorm : Φ.Normalising selectC) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT := by
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  have h195 := rayInjectiveExecutionEntries_expansion_disjointUnion hMGU (test?_objective hΦ)
    (vehicleWith?_objective hΨ) selectT_opClosed selectC_opClosed
    (fun b f ht hc => selectC_selectT_disjoint b f hc ht) hren hnorm
    (testVehicle?_noSelectedRay hΨ)
  rw [hswap] at h195
  exact (rayInjectiveExecutionEntries_presentationEquiv hMGU
    ((rayInjectiveExecutionRaw_reselect hMGU (test?_sameLinks hΦ)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ))).trans h195

/-- **Lemma 5.2's identity for a test against its vehicle, as sets** (ES2022 Prop 5.9's
use of Lemma 5.2): for a cut-free proof-structure, its test `Φ` for a switching, the
vehicle `Ψ = +t.Φ^ax_S` and H2 for `Φ` and `{±c}`, `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have
the same set of entries, `Ex` executing for `{±c} ∪ {±t}`, with H1′ from
`test?_renamesSelected`. -/
theorem test_vehicle_entries {p : ProofStructure n} {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hnorm : Φ.Normalising selectC) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT :=
  test_vehicle_entries_of_renamesSelected hMGU hΦ hΨ (test?_renamesSelected hcut hΦ) hnorm

/-- **So `Φ ⊥₁ Ψ` exactly when `Ex(Φ) ⊥₁ Ψ`**, ⊥₁ read on the sets of entries
(`SingleEntry`: ES2022 Def 5.1's `|Ex(Φ₁ ⊎ Φ₂)| = 1`, counting equal entries once):
Lemma 5.2 for ⊥₁ in Prop 5.9's instance, under the hypotheses of
`test_vehicle_entries`. -/
theorem test_vehicle_oneEntry_iff {p : ProofStructure n} {choices : List Bool}
    {Φ Ψ : RawConstellation signature} (hcut : p.cuts = []) (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hnorm : Φ.Normalising selectC) :
    SingleEntry (rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT) := by
  rw [test_vehicle_entries hMGU hcut hΦ hΨ hnorm]

end ProofStructure

end TranscendentalSyntax.MLL
