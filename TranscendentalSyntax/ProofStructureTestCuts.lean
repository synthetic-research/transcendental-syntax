import TranscendentalSyntax.PartialExecutionAbsorption
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# The tests of proof-structures with cuts

ES2022 Def 4.27 adds to the test of a proof-structure a star `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]`
for each cut `e` (`ProofStructure.cutStar`). Its rays link to the test's `+c.p_u(g·X)` by
instantiating the cut star's own variable, `X := g·X′`, so the test is not renaming-linked
(`ProofStructure.test?_not_renamingLinked`), and #201–#203's route to H1′ and H2, #221's
tree criterion and #224's instances counting classes were stated for cut-free structures.
This module lifts that restriction.

- **Rays and links.** A ray of a test is `−t` applied to a plain term, `±c.p_v(g·X)`, a cut
  star's `−c.p_v(X)`, or plain (`ProofStructure.test?_cutTestRay`). Two `c`-rays are linked
  for `{±c}` exactly when they have opposite signs and one position
  (`eq_not_of_dual_located`, `dual_c_X`), so two cut stars' rays never are
  (`not_dual_X_X`).
- **Unique partners** (`ProofStructure.test?_uniquePartners_withCuts`). A cut star's
  `−c.p_v(X)` carries the key `(false, v)` (`testKey`), as `−c.p_v(g·X)` does. Def 4.1 counts
  a cut's two ends as uses of its premises, so in a well-formed structure every key still
  occurs at most once, and both keys of a live position exactly once
  (`ProofStructure.count_testKeyList_test_le`, `ProofStructure.count_testKeyList_test_live`).
- **Absorbed links** (`ProofStructure.test?_absorbedLinked`, `PartialExecutionAbsorption`):
  with the cut stars' rays absorbed (`CutRay`) and `τ = g·X`. A cut star has only such rays,
  and its links are matchings: `+c.p_v(g·X)` is `−c.p_v(X)` with `X` replaced by `g·X`. So
  every diagram over a test is correct (`ProofStructure.test?_diagramsCorrect`), H1′ holds
  with `A = {±t}`, since a cut star has no `t`-ray
  (`ProofStructure.test?_renamesSelected_withCuts`), and H2 holds for well-formed structures (`ProofStructure.test?_normalising_withCuts`).
- **Lemma 5.2's identity, as sets** (`ProofStructure.test_vehicle_entries_withCuts`): for a
  well-formed proof-structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`,
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries, so `⊥^fin` and `⊥^1` on sets
  transfer (`ProofStructure.test_vehicle_orthogonalFin_iff_withCuts`, and the like).
- **The components are trees** (`ProofStructure.test?_dependencyAcyclic_withCuts`), by #221's
  oriented criterion. A cut star has no positive ray, so it is a top: no step up leaves it,
  and the steps up follow the parents of positions as without cuts.
- **Lemma 5.2's instance (ii), counting classes**
  (`ProofStructure.test_vehicle_executionRaw_presentationEquivalent_withCuts`): `Ex(Ex(Φ) ⊎ Ψ)`
  and `Ex(Φ ⊎ Ψ)` are equivalent presentations, multiplicities included, through #220's union
  theorem stated for correct diagrams
  (`rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees_of_diagramsCorrect`). So
  `⊥^fin` and `⊥^1` counting classes transfer, and Lemma 5.12 holds for the behaviour
  `{Ψ}^⊥` (`ProofStructure.test_lemma5_12_orthogonalFinClasses_withCuts`, and the like).

The cut-free statements of #201–#204, #221 and #224 are the case `p.cuts = []` of these.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for
well-formed proof-structures whose test and vehicle are constructed; no typing or
correctness. ES2022 Def 4.27 adds the cut stars; Prop 5.7 and Prop 5.9 concern cut-free
structures, Thm 4.31 does not. New implementation mathematics: the absorbed-link condition
and the counting of keys with cuts. Not here: the entries of components with cut stars
(#209's equal links fail at a cut star), the sequent's tests (Def 5.4), and Thm 4.31.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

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

/-! ## Links in a test with cuts -/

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

/-! ## Keys of the `c`-rays, cuts allowed -/

open Classical in
/-- **The key of a `c`-ray of a test with cuts**: `(sign, v)` for `±c.p_v(g·X)`, as #203's
`cKey`, and `(false, v)` for a cut star's `−c.p_v(X)`; `none` for every other ray. -/
noncomputable def testKey (t : Term signature) : Option (Bool × Fin n) :=
  if h : ∃ v : Fin n, t = coloured false (located v X) then some (false, Classical.choose h)
  else cKey t

theorem testKey_gX (b : Bool) (v : Fin n) : testKey (coloured b (located v gX)) = some (b, v) := by
  unfold testKey
  exact (dite_eq_right (fun ⟨_, hw⟩ => coloured_gX_ne_X hw)).trans (cKey_coloured b v)

theorem testKey_X (v : Fin n) : testKey (coloured false (located v X)) = some (false, v) := by
  unfold testKey
  have h : ∃ w : Fin n, coloured false (located v X) = coloured false (located w X) := ⟨v, rfl⟩
  rw [dite_eq_left h, ← (located_injective (coloured_inj (Classical.choose_spec h)).2).1]

/-- A `−t`-ray has no key. -/
theorem testKey_t (a : Term signature) : testKey (n := n) (colouredWith .t false a) = none := by
  have hne : ¬ ∃ v : Fin n, colouredWith .t false a = coloured false (located v X) := by
    rintro ⟨_, hw⟩
    unfold coloured colouredWith at hw
    injection hw with h₁
    injection h₁ with _ hf
    exact absurd hf (by decide)
  unfold testKey
  exact (dite_eq_right hne).trans (cKey_t a)

/-- A plain ray has no key. -/
theorem testKey_plain {t : Term signature} (ht : PlainTerm t) : testKey (n := n) t = none := by
  have hne : ¬ ∃ v : Fin n, t = coloured false (located v X) := by
    rintro ⟨_, rfl⟩
    cases ht
  unfold testKey
  exact (dite_eq_right hne).trans (cKey_plain ht)

theorem testKey_eq_some {t : Term signature} {κ : Bool × Fin n} (h : testKey t = some κ) :
    t = coloured κ.1 (located κ.2 gX) ∨ (κ.1 = false ∧ t = coloured false (located κ.2 X)) := by
  unfold testKey at h
  split at h
  case isTrue hex =>
    obtain rfl := Option.some.inj h
    exact Or.inr ⟨rfl, Classical.choose_spec hex⟩
  case isFalse => exact Or.inl (cKey_eq_some h)

/-- **The keys of a star's rays**, cuts allowed, in order. -/
noncomputable def testKeysOfStar (s : RawStar signature) : List (Bool × Fin n) :=
  (List.finRange s.1).filterMap (fun k => testKey (s.2 k))

/-- **The keys of a list of stars' rays**, star after star. -/
noncomputable def testKeyList (L : List (RawStar signature)) : List (Bool × Fin n) :=
  L.flatMap testKeysOfStar

theorem testKeysOfStar_unary (a : Term signature) :
    testKeysOfStar (n := n) (unaryStar a) = (testKey a).toList := by
  unfold testKeysOfStar unaryStar
  rw [show List.finRange 1 = [0] from rfl, List.filterMap_cons, List.filterMap_nil]
  cases testKey (n := n) a <;> rfl

theorem testKeysOfStar_binary (a b : Term signature) :
    testKeysOfStar (n := n) (binaryStar a b) = (testKey a).toList ++ (testKey b).toList := by
  unfold testKeysOfStar binaryStar
  rw [show List.finRange 2 = [0, 1] from rfl, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_nil]
  have h0 : (if ((0 : Fin 2) : Nat) = 0 then a else b) = a := rfl
  have h1 : (if ((1 : Fin 2) : Nat) = 0 then a else b) = b := rfl
  simp only [h0, h1]
  cases testKey (n := n) a <;> cases testKey (n := n) b <;> rfl

theorem testKeysOfStar_ternary (a b c : Term signature) :
    testKeysOfStar (n := n) (ternaryStar a b c) =
      (testKey a).toList ++ (testKey b).toList ++ (testKey c).toList := by
  unfold testKeysOfStar ternaryStar
  rw [show List.finRange 3 = [0, 1, 2] from rfl, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_cons, List.filterMap_nil]
  have h0 : (if ((0 : Fin 3) : Nat) = 0 then a else if ((0 : Fin 3) : Nat) = 1 then b else c) =
    a := rfl
  have h1 : (if ((1 : Fin 3) : Nat) = 0 then a else if ((1 : Fin 3) : Nat) = 1 then b else c) =
    b := rfl
  have h2 : (if ((2 : Fin 3) : Nat) = 0 then a else if ((2 : Fin 3) : Nat) = 1 then b else c) =
    c := rfl
  simp only [h0, h1, h2]
  cases testKey (n := n) a <;> cases testKey (n := n) b <;> cases testKey (n := n) c <;> rfl

theorem count_pos_testKeysOfStar {s : RawStar signature} {k : Fin s.1} {κ : Bool × Fin n}
    (h : testKey (s.2 k) = some κ) : 0 < (testKeysOfStar s).count κ :=
  List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨k, List.mem_finRange k, h⟩)

/-- **Within a star, a key counted once is at one position.** -/
theorem testKeysOfStar_index_eq {s : RawStar signature} {k k' : Fin s.1} {κ : Bool × Fin n}
    (hle : (testKeysOfStar s).count κ ≤ 1) (hk : testKey (s.2 k) = some κ)
    (hk' : testKey (s.2 k') = some κ) : k = k' := by
  by_cases hkk : k = k'
  · exact hkk
  · have h2 := countP_ge_two (p := fun k => testKey (n := n) (s.2 k) == some κ)
      (List.nodup_finRange s.1) (List.mem_finRange k) (List.mem_finRange k') hkk
      (by simp [hk]) (by simp [hk'])
    unfold testKeysOfStar at hle
    rw [List.count_filterMap] at hle
    omega

theorem count_testKeyList (L : List (RawStar signature)) (κ : Bool × Fin n) :
    (testKeyList L).count κ = (L.map (fun st => (testKeysOfStar st).count κ)).sum := by
  unfold testKeyList
  rw [List.count_flatMap]
  rfl

theorem count_testKeyList_append (L₁ L₂ : List (RawStar signature)) (κ : Bool × Fin n) :
    (testKeyList (L₁ ++ L₂)).count κ = (testKeyList L₁).count κ + (testKeyList L₂).count κ := by
  unfold testKeyList
  rw [List.flatMap_append, List.count_append]

/-- **In a constellation given by a list of stars, a key counted once is at one ray.** -/
theorem ofList_testKey_unique {L : List (RawStar signature)} {κ : Bool × Fin n}
    (hle : (testKeyList L).count κ ≤ 1) {i j : Nat}
    (r : IndexedRay (RawConstellation.ofList L) i) (s : IndexedRay (RawConstellation.ofList L) j)
    (hr : testKey r.value = some κ) (hs : testKey s.value = some κ) :
    i = j ∧ r.index.val = s.index.val := by
  rw [count_testKeyList] at hle
  have hri : L[i]? = some ⟨r.count, r.star⟩ := r.found
  have hsj : L[j]? = some ⟨s.count, s.star⟩ := s.found
  have hr0 : 0 < (testKeysOfStar (n := n) ⟨r.count, r.star⟩).count κ :=
    count_pos_testKeysOfStar (s := ⟨r.count, r.star⟩) (k := r.index) hr
  have hs0 : 0 < (testKeysOfStar (n := n) ⟨s.count, s.star⟩).count κ :=
    count_pos_testKeysOfStar (s := ⟨s.count, s.star⟩) (k := s.index) hs
  have hij : i = j := by
    by_cases hij : i = j
    · exact hij
    · have := add_le_sum_map (g := fun st => (testKeysOfStar (n := n) st).count κ) hij hri hsj
      omega
  subst hij
  refine ⟨rfl, ?_⟩
  have hle1 := Nat.le_trans (le_sum_map_of_getElem?
    (g := fun st => (testKeysOfStar (n := n) st).count κ) hri) hle
  cases r with
  | mk nr str hr' kr =>
      cases s with
      | mk ns sts hs' ks =>
          have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
            Option.some.inj (hr'.symm.trans hs')
          cases hst
          exact congrArg Fin.val (testKeysOfStar_index_eq hle1 hr hs)

/-- **Every key of a list of stars is carried by a ray** of its constellation. -/
theorem ofList_testKey_exists {L : List (RawStar signature)} {κ : Bool × Fin n}
    (h : κ ∈ testKeyList L) :
    ∃ (j : Nat) (s : IndexedRay (RawConstellation.ofList L) j), testKey s.value = some κ := by
  obtain ⟨st, hst, hκ⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hκ
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hst
  exact ⟨j, ⟨st.1, st.2, hj, k⟩, hk⟩

/-! ## The keys of a test, counted -/

namespace ProofStructure

theorem testKeysOfStar_atom {p : ProofStructure n} {v : Fin n} {s : RawStar signature}
    (h : p.atomTestStar? v = some s) : testKeysOfStar (n := n) s = [(true, v)] := by
  unfold atomTestStar? at h
  cases ha : p.address? v with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
          (colouredWith .c true (located v gX)) = s := by simpa [ha] using h
      subst h'
      rw [testKeysOfStar_binary, testKey_t]
      exact congrArg Option.toList (testKey_gX true v)

/-- **The keys of the atoms' stars** are the atoms, positive. -/
theorem testKeyList_atoms {p : ProofStructure n} :
    ∀ {ws : List (Fin n)} {atoms : List (RawStar signature)},
      ws.mapM p.atomTestStar? = some atoms →
        testKeyList (n := n) atoms = ws.map (fun w => (true, w))
  | [], atoms, h => by
      simp only [List.mapM_nil] at h
      cases h
      rfl
  | w :: ws, atoms, h => by
      rw [List.mapM_cons] at h
      cases hw : p.atomTestStar? w with
      | none => simp [hw] at h
      | some s =>
          cases hws : ws.mapM p.atomTestStar? with
          | none => simp [hw, hws] at h
          | some ss =>
              simp only [hw, hws, Option.bind_eq_bind, Option.bind_some] at h
              have h' : s :: ss = atoms := Option.some.inj h
              subst h'
              unfold testKeyList at testKeyList_atoms ⊢
              rw [List.flatMap_cons, testKeysOfStar_atom hw, testKeyList_atoms hws, List.map_cons]
              rfl

theorem testKeysOfStar_tensor (l : BinaryLink n) :
    testKeysOfStar (n := n) (tensorTestStar l) =
      [(false, l.left), (false, l.right), (true, l.principal)] := by
  unfold tensorTestStar
  rw [testKeysOfStar_ternary, testKey_gX, testKey_gX, testKey_gX]
  rfl

theorem testKeyList_par (l : BinaryLink n) (b : Bool) :
    testKeyList (n := n) (parTestStars l b) =
      if b then [(false, l.left), (false, l.right), (true, l.principal)]
      else [(false, l.left), (true, l.principal), (false, l.right)] := by
  unfold parTestStars testKeyList
  cases b
  · simp only [Bool.false_eq_true, ite_false, List.flatMap_cons, List.flatMap_nil,
      testKeysOfStar_binary, testKeysOfStar_unary, testKey_gX]
    rfl
  · simp only [ite_true, List.flatMap_cons, List.flatMap_nil, testKeysOfStar_binary,
      testKeysOfStar_unary, testKey_gX]
    rfl

theorem testKeysOfStar_conclusion (v : Fin n) :
    testKeysOfStar (n := n) (conclusionTestStar v) = [(false, v)] := by
  unfold conclusionTestStar
  rw [testKeysOfStar_binary, testKey_gX, testKey_plain (plainTerm_located v plainTerm_X)]
  rfl

/-- **A cut star's keys** are its two positions, negative. -/
theorem testKeysOfStar_cut (e : Edge n) :
    testKeysOfStar (n := n) (cutStar e) = [(false, e.1), (false, e.2)] := by
  unfold cutStar
  rw [testKeysOfStar_binary, testKey_X, testKey_X]
  rfl

theorem count_testKeyList_par (l : BinaryLink n) (b : Bool) (κ : Bool × Fin n) :
    (testKeyList (n := n) (parTestStars l b)).count κ = (linkKeys l).count κ := by
  rw [testKeyList_par]
  unfold linkKeys
  cases b
  · simp only [Bool.false_eq_true, ite_false, List.count_cons, List.count_nil]
    omega
  · simp only [ite_true, List.count_cons, List.count_nil]

/-- The keys of a cut's star. -/
def cutKeys (e : Edge n) : List (Bool × Fin n) := [(false, e.1), (false, e.2)]

/-- **The keys of a test, counted**, cuts allowed: the atoms', each link's, each
conclusion's and each cut's. -/
theorem count_testKeyList_test {p : ProofStructure n} {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    (κ : Bool × Fin n) :
    (testKeyList (testStars p choices atoms)).count κ =
      ((p.axioms.flatMap fun e => [e.1, e.2]).map (fun w => (true, w))).count κ +
        (p.tensors.map (fun l => (linkKeys l).count κ)).sum +
        (p.pars.map (fun l => (linkKeys l).count κ)).sum +
        (p.conclusions.map (fun v => ([(false, v)] : List (Bool × Fin n)).count κ)).sum +
        (p.cuts.map (fun e => (cutKeys e).count κ)).sum := by
  unfold testStars
  simp only [count_testKeyList_append]
  have hA : (testKeyList (n := n) atoms).count κ =
      ((p.axioms.flatMap fun e => [e.1, e.2]).map (fun w => (true, w))).count κ := by
    rw [testKeyList_atoms hatoms]
  have hT : (testKeyList (n := n) (p.tensors.map tensorTestStar)).count κ =
      (p.tensors.map (fun l => (linkKeys l).count κ)).sum := by
    unfold testKeyList
    rw [List.flatMap_map, List.count_flatMap]
    have hf : (List.count κ ∘ fun a => testKeysOfStar (n := n) (tensorTestStar a)) =
        (fun l => (linkKeys l).count κ) :=
      funext fun l => by simp only [Function.comp, testKeysOfStar_tensor, linkKeys]
    rw [hf]
  have hP : (testKeyList (n := n) ((p.pars.zip choices).flatMap
      (fun lc => parTestStars lc.1 lc.2))).count κ =
      (p.pars.map (fun l => (linkKeys l).count κ)).sum := by
    unfold testKeyList
    rw [List.flatMap_assoc, List.count_flatMap]
    have hf : (List.count κ ∘ fun x =>
        List.flatMap (testKeysOfStar (n := n)) (parTestStars x.1 x.2)) =
        (fun l => (linkKeys l).count κ) ∘ Prod.fst :=
      funext fun lc => count_testKeyList_par lc.1 lc.2 κ
    rw [hf, ← List.map_map, List.map_fst_zip (by omega)]
  have hC : (testKeyList (n := n) (p.conclusions.map conclusionTestStar)).count κ =
      (p.conclusions.map (fun v => ([(false, v)] : List (Bool × Fin n)).count κ)).sum := by
    unfold testKeyList
    rw [List.flatMap_map, List.count_flatMap]
    have hf : (List.count κ ∘ fun a => testKeysOfStar (n := n) (conclusionTestStar a)) =
        (fun v => ([(false, v)] : List (Bool × Fin n)).count κ) :=
      funext fun v => by simp only [Function.comp, testKeysOfStar_conclusion]
    rw [hf]
  have hE : (testKeyList (n := n) (p.cuts.map cutStar)).count κ =
      (p.cuts.map (fun e => (cutKeys e).count κ)).sum := by
    unfold testKeyList
    rw [List.flatMap_map, List.count_flatMap]
    have hf : (List.count κ ∘ fun e => testKeysOfStar (n := n) (cutStar e)) =
        (fun e => (cutKeys e).count κ) :=
      funext fun e => by simp only [Function.comp, testKeysOfStar_cut, cutKeys]
    rw [hf]
  rw [hA, hT, hP, hC, hE]

theorem count_cutKeys_true (v : Fin n) : ∀ es : List (Edge n),
    (es.map (fun e => (cutKeys e).count (true, v))).sum = 0
  | [] => rfl
  | e :: es => by
      rw [List.map_cons, List.sum_cons, count_cutKeys_true v es]
      simp [cutKeys]

theorem count_cutKeys_false (v : Fin n) : ∀ es : List (Edge n),
    (es.map (fun e => (cutKeys e).count (false, v))).sum = (es.flatMap fun e => [e.1, e.2]).count v
  | [] => rfl
  | e :: es => by
      rw [List.map_cons, List.sum_cons, count_cutKeys_false v es, List.flatMap_cons,
        List.count_append]
      have he : (cutKeys e).count (false, v) = [e.1, e.2].count v := by
        unfold cutKeys
        by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2]
      rw [he]

/-- **A positive key is counted as often as its position is the target of a link**, cuts
allowed: a cut star's rays are negative. -/
theorem count_true_testKeyList_test {p : ProofStructure n} {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    (v : Fin n) :
    (testKeyList (testStars p choices atoms)).count (true, v) = p.introCount v := by
  rw [count_testKeyList_test hlen hatoms, count_map_true, count_cutKeys_true, introCount_eq_sum,
    sum_map_endCount]
  have hc : ∀ w : Fin n, ([(false, w)] : List (Bool × Fin n)).count (true, v) = 0 := by
    intro w
    simp
  have hl : (fun l : BinaryLink n => (linkKeys l).count (true, v)) = principalCount v :=
    funext fun l => by
      rw [count_linkKeys_true]
      by_cases h : l.principal = v <;> simp [principalCount, h]
  rw [hl]
  simp only [hc, sum_map_zero]
  omega

/-- **A negative key is counted as often as its position is the source of a link or an
end of a cut, plus once if it is a conclusion.** -/
theorem count_false_testKeyList_test {p : ProofStructure n} {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    (v : Fin n) :
    (testKeyList (testStars p choices atoms)).count (false, v) =
      p.useCount v + p.conclusions.count v := by
  rw [count_testKeyList_test hlen hatoms, count_map_true_false, count_cutKeys_false,
    useCount_eq_sum, sum_map_endCount, List.map_append, List.sum_append]
  have hc : ∀ w : Fin n, ([(false, w)] : List (Bool × Fin n)).count (false, v) =
      if w = v then 1 else 0 := by
    intro w
    by_cases h : w = v <;> simp [h]
  have hl : (fun l : BinaryLink n => (linkKeys l).count (false, v)) = premiseCount v :=
    funext fun l => count_linkKeys_false l v
  rw [hl]
  simp only [hc, sum_map_ite_eq]
  omega

/-! ## What well-formedness gives, cuts allowed -/

variable {p : ProofStructure n}

/-- **A position used by a link or a cut is live** (Def 4.1). -/
theorem live_of_useCount_pos_withCuts (hwf : p.WellFormed = true) {v : Fin n}
    (h : 0 < p.useCount v) : v ∈ p.live := by
  obtain ⟨-, -, hlk, hcut, -⟩ := (wellFormed_iff p).mp hwf
  rw [useCount_eq_sum] at h
  by_cases hl : 0 < ((p.tensors ++ p.pars).map (premiseCount v)).sum
  · obtain ⟨l, hl, hpos⟩ := exists_of_sum_pos hl
    by_cases h1 : l.left = v
    · exact h1 ▸ (hlk l hl).2.1
    · by_cases h2 : l.right = v
      · exact h2 ▸ (hlk l hl).2.2
      · exact absurd hpos (by simp [premiseCount, h1, h2])
  · obtain ⟨e, he, hpos⟩ := exists_of_sum_pos (f := endCount v) (l := p.cuts) (by omega)
    rcases end_of_endCount_pos hpos with rfl | rfl
    · exact (hcut e he).1
    · exact (hcut e he).2.1

/-- **In a well-formed structure, every key of a test occurs at most once**, cuts
allowed. -/
theorem count_testKeyList_test_le (hwf : p.WellFormed = true) {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    (κ : Bool × Fin n) : (testKeyList (testStars p choices atoms)).count κ ≤ 1 := by
  obtain ⟨b, v⟩ := κ
  obtain ⟨-, -, -, -, hcnt⟩ := (wellFormed_iff p).mp hwf
  cases b
  · rw [count_false_testKeyList_test hlen hatoms, count_conclusions hwf]
    by_cases hv : v ∈ p.live
    · have hu := (hcnt v hv).2
      by_cases hu0 : p.useCount v = 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hv, hu0⟩ h)]
        omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hu0)]
        omega
    · have hu0 : ¬ 0 < p.useCount v := fun h => hv (live_of_useCount_pos_withCuts hwf h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hv)]
      omega
  · rw [count_true_testKeyList_test hlen hatoms]
    by_cases hv : v ∈ p.live
    · exact Nat.le_of_eq (hcnt v hv).1
    · have : ¬ 0 < p.introCount v := fun h => hv (live_of_introCount_pos hwf h)
      omega

/-- **Both keys of a live position occur exactly once**, cuts allowed. -/
theorem count_testKeyList_test_live (hwf : p.WellFormed = true) {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    {v : Fin n} (hv : v ∈ p.live) (b : Bool) :
    (testKeyList (testStars p choices atoms)).count (b, v) = 1 := by
  obtain ⟨-, -, -, -, hcnt⟩ := (wellFormed_iff p).mp hwf
  cases b
  · rw [count_false_testKeyList_test hlen hatoms, count_conclusions hwf]
    have hu := (hcnt v hv).2
    by_cases hu0 : p.useCount v = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hv, hu0⟩ h)]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hu0)]
      omega
  · rw [count_true_testKeyList_test hlen hatoms]
    exact (hcnt v hv).1

/-- **A key of a test is at a live position**, cuts allowed. -/
theorem live_of_count_testKeyList_pos (hwf : p.WellFormed = true) {choices : List Bool}
    {atoms : List (RawStar signature)} (hlen : choices.length = p.pars.length)
    (hatoms : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms)
    {b : Bool} {v : Fin n} (h : 0 < (testKeyList (testStars p choices atoms)).count (b, v)) :
    v ∈ p.live := by
  cases b
  · rw [count_false_testKeyList_test hlen hatoms, count_conclusions hwf] at h
    by_cases hu : 0 < p.useCount v
    · exact live_of_useCount_pos_withCuts hwf hu
    · by_cases hc : v ∈ p.live ∧ p.useCount v = 0
      · exact hc.1
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)] at h
        omega
  · rw [count_true_testKeyList_test hlen hatoms] at h
    exact live_of_introCount_pos hwf h

/-! ## Unique partners, cuts allowed -/

/-- A ray of a test with a colour in `{±c}` has its key. -/
private theorem testKey_of_selectC {r : Term signature} (hr : CutTestRay (n := n) r)
    (hc : HasSelectedColour selectC r) :
    ∃ (b : Bool) (v : Fin n), testKey r = some (b, v) ∧
      (r = coloured b (located v gX) ∨ (b = false ∧ r = coloured false (located v X))) := by
  rcases hr.of_selectC hc with ⟨b, v, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨b, v, testKey_gX b v, Or.inl rfl⟩
  · exact ⟨false, v, testKey_X v, Or.inr ⟨rfl, rfl⟩⟩

/-- **Two `c`-rays of a test linked for `{±c}` have keys of opposite signs at one
position.** -/
private theorem testKey_of_dual {r s : Term signature} (hr : CutTestRay (n := n) r)
    (hs : CutTestRay (n := n) s) (hd : Dual selectC r s) {b : Bool} {v : Fin n}
    (hk : testKey r = some (b, v)) : testKey s = some (!b, v) := by
  obtain ⟨b', v', hk', hs'⟩ := testKey_of_selectC hs hd.2.1
  obtain ⟨b₀, v₀, hk₀, hr'⟩ := testKey_of_selectC hr hd.1
  rw [hk] at hk₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk₀)
  have key : b' = !b ∧ v' = v := by
    rcases hr' with rfl | ⟨rfl, rfl⟩ <;> rcases hs' with rfl | ⟨rfl, rfl⟩ <;>
      exact eq_not_of_dual_located hd
  rw [hk', key.1, key.2]

/-- **A key's partner key is dual**: a ray with key `(b, v)` is linked for `{±c}` to every
ray with key `(!b, v)`. -/
private theorem dual_of_testKey {r s : Term signature} {b : Bool} {v : Fin n}
    (hr : testKey r = some (b, v)) (hs : testKey s = some (!b, v)) : Dual selectC r s := by
  cases b
  · have hs' : s = coloured true (located v gX) := by
      rcases testKey_eq_some hs with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp)
    rcases testKey_eq_some hr with hr' | ⟨-, hr'⟩
    · rw [hr', hs']
      exact dual_c false v
    · rw [hr', hs']
      exact dual_X_c v
  · have hr' : r = coloured true (located v gX) := by
      rcases testKey_eq_some hr with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by simp)
    rcases testKey_eq_some hs with hs' | ⟨-, hs'⟩
    · rw [hr', hs']
      exact dual_c true v
    · rw [hr', hs']
      exact dual_c_X v

/-- **Unique partners in a test, cuts allowed** (#202's `RawConstellation.UniquePartners`):
in a well-formed proof-structure, every `c`-ray of a test is linked for `{±c}` to exactly
one ray. A cut's two ends are its premises' uses (Def 4.1), so each key still occurs once
among the test's rays, a cut star's `−c.p_v(X)` carrying the key `(false, v)`. -/
theorem test?_uniquePartners_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.UniquePartners selectC := by
  obtain ⟨hlen, atoms, hatoms, hΦ⟩ := test?_stars h
  obtain ⟨L', hΦ', hL'⟩ := test?_cutTestRay h
  have hLL : L' = testStars p choices atoms :=
    List.ext_getElem? fun i => congrFun (hΦ'.symm.trans hΦ) i
  subst hLL
  subst hΦ'
  have hray : ∀ {j : Nat} (s : IndexedRay (RawConstellation.ofList (testStars p choices atoms)) j),
      CutTestRay (n := n) s.value := by
    intro j s
    obtain ⟨st, hst, k, hk⟩ := RawConstellation.ofList_ray s
    rw [hk]
    exact hL' st hst k
  intro i r hr
  obtain ⟨b, v, hkey, -⟩ := testKey_of_selectC (hray r) hr
  have hmem : (b, v) ∈ testKeyList (n := n) (testStars p choices atoms) := by
    obtain ⟨st, hst, k, hk⟩ := RawConstellation.ofList_ray r
    exact List.mem_flatMap.mpr ⟨st, hst, List.mem_filterMap.mpr ⟨k, List.mem_finRange k, hk ▸ hkey⟩⟩
  have hv : v ∈ p.live :=
    live_of_count_testKeyList_pos hwf hlen hatoms (List.count_pos_iff.mpr hmem)
  have hpartner : (!b, v) ∈ testKeyList (n := n) (testStars p choices atoms) :=
    List.count_pos_iff.mp (by rw [count_testKeyList_test_live hwf hlen hatoms hv]; decide)
  obtain ⟨j, s, hs⟩ := ofList_testKey_exists hpartner
  refine ⟨j, s, dual_of_testKey hkey hs, fun j' s' hd => ?_⟩
  exact ofList_testKey_unique (count_testKeyList_test_le hwf hlen hatoms (!b, v)) s' s
    (testKey_of_dual (hray r) (hray s') hd hkey) hs

end ProofStructure

/-! ## Absorbed links in a test -/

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

/-- The rays of a test with a colour in `{±c}`, from its list of stars. -/
private theorem cutTestRay_of {L : List (RawStar signature)}
    (hL : ∀ s ∈ L, CutTestStar (n := n) s) {j : Nat}
    (s : IndexedRay (RawConstellation.ofList L) j) :
    CutTestRay (n := n) s.value := by
  obtain ⟨st, hst, k, hk⟩ := RawConstellation.ofList_ray s
  rw [hk]
  exact hL st hst k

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
      rcases (cutTestRay_of hL t).of_selectC ht with h1 | ⟨v, h1⟩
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
      rcases (cutTestRay_of hL s).of_selectC hd.1 with ⟨b, w, h1⟩ | h1
      · exact absurd (h1 ▸ hs) (not_cutRay_gX b w)
      · exact h1
    obtain ⟨b', w, hw⟩ : ∃ (b' : Bool) (w : Fin n), s'.value = coloured b' (located w gX) := by
      rcases (cutTestRay_of hL s').of_selectC hd.2.1 with h1 | ⟨w, h1⟩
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
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT := by
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  have h195 := rayInjectiveExecutionEntries_expansion_disjointUnion hMGU (test?_objective hΦ)
    (vehicleWith?_objective hΨ) selectT_opClosed selectC_opClosed
    (fun b f ht hc => selectC_selectT_disjoint b f hc ht) (test?_renamesSelected_withCuts hΦ)
    (test?_normalising_withCuts hwf hΦ) (testVehicle?_noSelectedRay hΨ)
  rw [hswap] at h195
  exact (rayInjectiveExecutionEntries_presentationEquiv hMGU
    ((rayInjectiveExecutionRaw_reselect hMGU (test?_sameLinks hΦ)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ))).trans h195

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

/-! ## The components of a test are trees, cuts allowed -/

/-- **A cut star has the shape of a test's star** (#221's `TestStarShape`): it has no `c`-ray
`±c.p_v(g·X)`. -/
theorem cutStar_shape (e : Edge n) : TestStarShape p (cutStar e) := by
  have hne : ∀ (k : Fin (cutStar e).1) (b : Bool) (v : Fin n),
      (cutStar e).2 k ≠ coloured b (located v gX) := by
    intro k b v hk
    change (if k.val = 0 then coloured false (located e.1 X)
      else coloured false (located e.2 X)) = coloured b (located v gX) at hk
    by_cases h0 : k.val = 0
    · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at hk
      exact coloured_gX_ne_X hk.symm
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at hk
      exact coloured_gX_ne_X hk.symm
  exact ⟨fun k _ v _ hk _ => absurd hk (hne k true v),
    fun k _ v _ hk _ => absurd hk (hne k false v)⟩

/-- **Every star of the test of a well-formed structure has that shape**, cuts allowed. -/
theorem test?_shape_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ st ∈ L, TestStarShape p st := by
  obtain ⟨-, atoms, hatoms, rfl⟩ := test?_stars h
  refine ⟨_, rfl, fun st hst => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hst
  rcases hst with (((hs | ⟨l, hl, rfl⟩) | ⟨lc, hlc, hs⟩) | ⟨w, -, rfl⟩) | ⟨e, -, rfl⟩
  · obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hatoms st hs
    exact atomTestStar?_shape hv
  · exact tensorTestStar_shape hwf hl
  · exact parTestStars_shape hwf (List.of_mem_zip hlc).1 lc.2 st hs
  · exact conclusionTestStar_shape w
  · exact cutStar_shape e

/-- **No star of a test has a cut star's ray beside a positive ray**: a cut star has no
positive ray, and the other stars have no cut star's ray. -/
def NoCutBesidePositive (st : RawStar signature) : Prop :=
  ∀ (k k' : Fin st.1) (w v : Fin n), st.2 k = coloured false (located w X) →
    st.2 k' = coloured true (located v gX) → False

theorem test?_noCutBesidePositive {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ st ∈ L, NoCutBesidePositive (n := n) st := by
  have hfree : ∀ st : RawStar signature, CutFreeTestStar (n := n) st →
      NoCutBesidePositive (n := n) st := fun st hst k _ w _ hk _ =>
    (hst k).not_cutRay (hk ▸ cutRay_X w)
  exact test?_forall (fun _ _ hv => hfree _ (atomTestStar?_cutFree hv))
    (fun _ => hfree _ (cutFreeTestStar_ternary (cutFreeTestRay_c false _)
      (cutFreeTestRay_c false _) (cutFreeTestRay_c true _)))
    (fun l b st hs => hfree _ (parTestStars_cutFree l b st hs))
    (fun v => hfree _ (cutFreeTestStar_binary (cutFreeTestRay_c false v)
      (Or.inr (Or.inr (plainTerm_located v plainTerm_X)))))
    (fun e _ _ k' _ v _ hk' => by
      change (if k'.val = 0 then coloured false (located e.1 X)
        else coloured false (located e.2 X)) = coloured true (located v gX) at hk'
      by_cases h0 : k'.val = 0
      · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at hk'
        exact coloured_gX_ne_X hk'.symm
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at hk'
        exact coloured_gX_ne_X hk'.symm)
    h

/-- Two positive rays at one star of a test are at one position. -/
private theorem pos_pos_index {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, TestStarShape p st) {i : Nat}
    (r s : IndexedRay (RawConstellation.ofList L) i) {v v' : Fin n}
    (hr : r.value = coloured true (located v gX)) (hs : s.value = coloured true (located v' gX)) :
    r.index.val = s.index.val := by
  cases r with
  | mk nr str hr' kr =>
      cases s with
      | mk ns sts hs' ks =>
          have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
            Option.some.inj (hr'.symm.trans hs')
          cases hst
          exact congrArg Fin.val ((hL _ (List.mem_of_getElem? hr')).1 kr ks v v' hr hs)

/-- A negative ray at `w` and a positive ray at `v′`, at one star of a test, make `w` a
premise of the link concluding at `v′`. -/
private theorem neg_pos_parent {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, TestStarShape p st) {i : Nat}
    (s r : IndexedRay (RawConstellation.ofList L) i) {w v' : Fin n}
    (hs : s.value = coloured false (located w gX)) (hr : r.value = coloured true (located v' gX)) :
    ∃ b, p.parent? w = some (v', b) := by
  cases s with
  | mk ns sts hs' ks =>
      cases r with
      | mk nr str hr' kr =>
          have hst : (⟨ns, sts⟩ : RawStar signature) = ⟨nr, str⟩ :=
            Option.some.inj (hs'.symm.trans hr')
          cases hst
          exact (hL _ (List.mem_of_getElem? hs')).2 ks kr w v' hs hr

/-- A cut star's ray and a positive ray are never at one star of a test. -/
private theorem cut_pos_false {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, NoCutBesidePositive (n := n) st) {i : Nat}
    (s r : IndexedRay (RawConstellation.ofList L) i) {w v : Fin n}
    (hs : s.value = coloured false (located w X)) (hr : r.value = coloured true (located v gX)) :
    False := by
  cases s with
  | mk ns sts hs' ks =>
      cases r with
      | mk nr str hr' kr =>
          have hst : (⟨ns, sts⟩ : RawStar signature) = ⟨nr, str⟩ :=
            Option.some.inj (hs'.symm.trans hr')
          cases hst
          exact hL _ (List.mem_of_getElem? hs') ks kr w v hs hr

/-- **Links in a test are oriented** by their positive ends, `+c.p_v(g·X)`, cuts allowed: a
link joins `±c.p_v(g·X)` to `∓c.p_v(g·X)`, or `+c.p_v(g·X)` to a cut star's `−c.p_v(X)`. -/
theorem test?_oriented_withCuts {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : Φ.Oriented selectC (testPositive n) := by
  obtain ⟨L, rfl, hL⟩ := test?_cutTestRay h
  intro i j r s hd
  have hX : ∀ w : Fin n, ¬ testPositive n (coloured false (located w X)) :=
    fun w ⟨_, hu⟩ => coloured_gX_ne_X hu.symm
  rcases (cutTestRay_of hL r).of_selectC hd.1 with ⟨b, v, hrv⟩ | ⟨v, hrv⟩ <;>
    rcases (cutTestRay_of hL s).of_selectC hd.2.1 with ⟨b', v', hsv⟩ | ⟨v', hsv⟩
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨rfl, -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff, testPositive_coloured_iff]
    cases b <;> simp
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨hb, -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff]
    cases b
    · exact absurd hb (by decide)
    · exact ⟨fun _ => hX v', fun _ => rfl⟩
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨hb', -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff, hb']
    exact ⟨fun h' => absurd h' (hX v), fun h' => absurd rfl h'⟩
  · rw [hrv, hsv] at hd
    exact absurd hd (not_dual_X_X v v')

/-- **At most one positive ray at each star of a test**, cuts allowed. -/
theorem test?_atMostOnePositive_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.AtMostOnePositive selectC (testPositive n) := by
  obtain ⟨L, rfl, hL⟩ := test?_shape_withCuts hwf h
  intro i r s _ _ hr hs
  obtain ⟨v, hrv⟩ := hr
  obtain ⟨v', hsv⟩ := hs
  exact pos_pos_index hL r s hrv hsv

/-- **The steps up in a test never return**, cuts allowed. A step up from a star's positive
ray `+c.p_v(g·X)` arrives at `−c.p_v(g·X)` or at a cut star's `−c.p_v(X)`; a cut star has no
positive ray, so no step up leaves it, and the steps up follow the parents of positions as
in the cut-free case (#221). -/
theorem test?_upAcyclic_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.UpAcyclic selectC (testPositive n) := by
  obtain ⟨L, hΦ, hL⟩ := test?_shape_withCuts hwf h
  obtain ⟨L', hΦ', hL'⟩ := test?_cutTestRay h
  obtain ⟨L'', hΦ'', hL''⟩ := test?_noCutBesidePositive h
  have hLL : L' = L := List.ext_getElem? fun i => congrFun (hΦ'.symm.trans hΦ) i
  have hLL' : L'' = L := List.ext_getElem? fun i => congrFun (hΦ''.symm.trans hΦ) i
  subst hLL
  have hcut : ∀ st ∈ L', NoCutBesidePositive (n := n) st :=
    fun st hst => hL'' st (by rw [hLL']; exact hst)
  have haddr : ∀ a : Fin n, p.IsAtom a = true → (p.address? a).isSome :=
    fun a ha => test?_address h ha
  subst hΦ'
  have hneg : ∀ {j : Nat} (s : IndexedRay (RawConstellation.ofList L') j) {v : Fin n},
      Dual selectC (coloured true (located v gX)) s.value →
        s.value = coloured false (located v gX) ∨ s.value = coloured false (located v X) := by
    intro j s v hd
    rcases (cutTestRay_of hL' s).of_selectC hd.2.1 with ⟨b', v', hs⟩ | ⟨v', hs⟩
    · rw [hs] at hd ⊢
      obtain ⟨hb, hv⟩ := eq_not_of_dual_located hd
      rw [hb, hv]
      exact Or.inl rfl
    · rw [hs] at hd ⊢
      obtain ⟨-, hv⟩ := eq_not_of_dual_located hd
      rw [hv]
      exact Or.inr rfl
  have inv : ∀ {x m y : Nat} {k : Nat × Nat},
      (RawConstellation.ofList L').UpPath selectC (testPositive n) x m y k → 0 < m →
        ∃ (v₀ w : Fin n) (r₀ : IndexedRay (RawConstellation.ofList L') x)
          (s : IndexedRay (RawConstellation.ofList L') y),
          r₀.value = coloured true (located v₀ gX) ∧ p.parentIter (m - 1) v₀ = some w ∧
            s.key = k ∧ (s.value = coloured false (located w gX) ∨
              s.value = coloured false (located w X)) := by
    intro x m y k hp
    induction hp with
    | nil => exact fun h0 => absurd h0 (Nat.lt_irrefl 0)
    | @snoc m y z k₀ k hp hs ih =>
        intro _
        obtain ⟨r, s, ⟨v, hrv⟩, hd, hsk⟩ := hs
        have hsv := hneg s (hrv ▸ hd)
        by_cases hm : m = 0
        · subst hm
          obtain rfl := hp.eq_of_zero
          exact ⟨v, v, r, s, hrv, rfl, hsk, hsv⟩
        · obtain ⟨v₀, w, r₀, s₀, hr₀, hiter, -, hs₀⟩ := ih (Nat.pos_of_ne_zero hm)
          rcases hs₀ with hs₀ | hs₀
          · obtain ⟨b, hb⟩ := neg_pos_parent hL s₀ r hs₀ hrv
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            refine ⟨v₀, v, r₀, s, hr₀, ?_, hsk, hsv⟩
            rw [show m' + 1 + 1 - 1 = m' + 1 by omega, parentIter_succ']
            rw [show m' + 1 - 1 = m' by omega] at hiter
            rw [hiter]
            simp [hb]
          · exact (cut_pos_false hcut s₀ r hs₀ hrv).elim
  intro x m k hp
  obtain ⟨v₀, w, r₀, s, hr₀, hiter, -, hs⟩ := inv hp (Nat.succ_pos m)
  rcases hs with hs | hs
  · obtain ⟨b, hb⟩ := neg_pos_parent hL s r₀ hs hr₀
    apply parentIter_ne_self hwf haddr v₀ m
    rw [parentIter_succ']
    rw [show m + 1 - 1 = m by omega] at hiter
    rw [hiter]
    simp [hb]
  · exact cut_pos_false hcut s r₀ hs hr₀

/-- **The dependency graph of a test is acyclic** for `{±c}`, cuts allowed: by #221's
oriented criterion, with the unique partners above. -/
theorem test?_dependencyAcyclic_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    DependencyAcyclic Φ selectC :=
  RawConstellation.UniquePartners.dependencyAcyclic_of_oriented
    (test?_uniquePartners_withCuts hwf h) (test?_oriented_withCuts h)
    (test?_atMostOnePositive_withCuts hwf h) (test?_upAcyclic_withCuts hwf h)

/-- **So every component of a test is a tree** (#207's `TreeComponent`), cuts allowed. -/
theorem test?_treeComponent_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) (N o : Nat) :
    Φ.TreeComponent selectC N o :=
  (test?_dependencyAcyclic_withCuts hwf h).treeComponent N o

/-! ## Lemma 5.2's instance (ii), counting classes, cuts allowed -/

/-- **No ray of the vehicle is a cut star's ray**: its rays are `+t`-rays. -/
theorem testVehicle?_not_cutRay {Ψ : RawConstellation signature} (hΨ : p.testVehicle? = some Ψ)
    {i : Nat} (r : IndexedRay Ψ i) : ¬ CutRay (n := n) r.value := by
  obtain ⟨a, _, hr⟩ := vehicleWith?_rays hΨ r
  rintro ⟨v, x, hx⟩
  rw [hr] at hx
  unfold coloured colouredWith at hx
  injection hx with h₁
  injection h₁ with hb
  exact absurd hb (by decide)

/-- **Lemma 5.2's instance (ii), counting classes, cuts allowed**: for a well-formed
proof-structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`,
`Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent presentations, multiplicities included, `Ex`
executing for `{±c} ∪ {±t}`. #224's route, through #220's union theorem for correct
diagrams: the union's diagrams are correct by the absorbed links, and its components are
trees since the test's are. -/
theorem test_vehicle_executionRaw_presentationEquivalent_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
        selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  have h' : Ψ.NoSelectedRay selectC := testVehicle?_noSelectedRay hΨ
  obtain ⟨N, hN⟩ := test?_supportBelow hΦ
  obtain ⟨M, hM⟩ := vehicleWith?_supportBelow hΨ
  have h220 := rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees_of_diagramsCorrect hMGU
    (test?_objective hΦ) (vehicleWith?_objective hΨ) selectT_opClosed selectC_opClosed
    (fun b f ht hc => selectC_selectT_disjoint b f hc ht) (test?_renamesSelected_withCuts hΦ) h'
    (hN.disjointUnion hM)
    (RawConstellation.UniquePartners.disjointUnion (test?_uniquePartners_withCuts hwf hΦ) h')
    ((test?_absorbedLinked hΦ).disjointUnion h' (testVehicle?_not_cutRay hΨ)).diagramsCorrect
    (fun o => ((test?_dependencyAcyclic_withCuts hwf hΦ).disjointUnion h').treeComponent _ o.val)
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  rw [hswap] at h220
  obtain ⟨e₁⟩ := h220
  obtain ⟨e₀⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT)
    ((rayInjectiveExecutionRaw_reselect hMGU (test?_sameLinks hΦ)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ))
  exact ⟨e₀.trans e₁⟩

/-- **So the test beside the vehicle and its execution beside the vehicle have finitely many
classes together**, cuts allowed. -/
theorem test_vehicle_finiteClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).FiniteClasses selectCT ↔
      (Φ.disjointUnion Ψ).FiniteClasses selectCT :=
  RawConstellation.FiniteClasses.iff_of_executionEquivalent hMGU
    (test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ)

/-- **And exactly one class together**, cuts allowed. -/
theorem test_vehicle_singleClass_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).SingleClass selectCT ↔
      (Φ.disjointUnion Ψ).SingleClass selectCT :=
  RawConstellation.SingleClass.iff_of_executionEquivalent hMGU
    (test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ)

/-- **Lemma 5.2 for `⊥^fin` counting classes, for a test against its vehicle**, cuts
allowed. -/
theorem test_vehicle_orthogonalFinClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Φ Ψ ↔
      OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  (test_vehicle_finiteClasses_iff_withCuts hMGU hwf hΦ hΨ).symm

/-- **Lemma 5.2 for `⊥^1` counting classes, for a test against its vehicle**, cuts
allowed. -/
theorem test_vehicle_orthogonalOneClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Φ Ψ ↔
      OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  (test_vehicle_singleClass_iff_withCuts hMGU hwf hΦ hΨ).symm

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^fin` counting
classes, cuts allowed. -/
theorem vehicle_test_orthogonalFinClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Ψ Φ ↔
      OrthogonalFinClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalFinClasses_comm selectCT Ψ Φ,
    orthogonalFinClasses_comm selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalFinClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^1` counting classes,
cuts allowed. -/
theorem vehicle_test_orthogonalOneClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Ψ Φ ↔
      OrthogonalOneClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalOneClasses_comm selectCT Ψ Φ,
    orthogonalOneClasses_comm selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalOneClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^fin` counting classes, for the tests**, cuts allowed: the behaviour
`{Ψ}^⊥` of the vehicle contains the test `Φ` exactly when it contains `Ex(Φ)`. -/
theorem test_lemma5_12_orthogonalFinClasses_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  refine lemma5_12_orthogonalFinClasses_of_executions hMGU ?_
  rintro _ rfl
  exact test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^1` counting classes, for the tests**, cuts allowed. -/
theorem test_lemma5_12_orthogonalOneClasses_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  refine lemma5_12_orthogonalOneClasses_of_executions hMGU ?_
  rintro _ rfl
  exact test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ

end ProofStructure

end TranscendentalSyntax.MLL
