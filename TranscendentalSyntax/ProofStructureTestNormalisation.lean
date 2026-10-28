import TranscendentalSyntax.PartialExecutionNormalisation
import TranscendentalSyntax.ProofStructureTestExecution

/-!
# The tests of a well-formed proof-structure have unique partners

ES2022 Prop 5.9's proof applies Lemma 5.2 to the test `Φ_S^{test(ϕ)}` of a cut-free
proof-structure (Def 4.27) against the vehicle `+t.Φ^ax_S`. `ProofStructureTestExecution`
(#201) proves the identity Lemma 5.2 rests on, `Ex(Ex(Φ) ⊎ Φ′) = Ex(Φ ⊎ Φ′)`, for that
instance as sets of entries, given H1′ and normalisation (H2, `RawConstellation.Normalising`)
for the test and `{±c}`. #202's sufficient condition for H2
(`RawConstellation.UniquePartners.normalising`) asks for unique partners. This module proves
them for the tests of well-formed proof-structures, with or without cuts, and from them H2
and the identity for cut-free ones:
- **Keys.** A `c`-ray `±c.p_v(g·X)` of a test has the key `(sign, v)` (`cKey`), and so does
  a cut star's `−c.p_v(X)`, the key `(false, v)` (`testKey`); other rays have none. A star's
  keys and a list of stars' keys are read off ray by ray (`keysOfStar`, `keyList`;
  `testKeysOfStar`, `testKeyList`). In a constellation given by a list of stars, a key that
  occurs once in the list's keys is carried by one ray only, at one star and one position
  (`ofList_key_unique`, `ofList_testKey_unique`), and every key of the list is carried by a
  ray (`ofList_key_exists`, `ofList_testKey_exists`).
- **Counting keys.** In the test of a structure, the positive key `(true, v)` occurs as often
  as `v` is the target of a link (`introCount`), from the atoms' stars and the tensor and par
  conclusions' (`ProofStructure.count_true_testKeyList_test`). The negative key `(false, v)`
  occurs as often as `v` is the source of a link or an end of a cut (`useCount`: Def 4.1
  counts a cut's two ends as uses of its premises), plus once if `v` is a conclusion of the
  structure (`ProofStructure.count_false_testKeyList_test`). Def 4.1's constraints
  (`ProofStructure.WellFormed`) make every live position the target of exactly one link and
  the source of at most one, and a conclusion exactly when it is the source of none. So
  every key occurs at most once (`ProofStructure.count_testKeyList_test_le`), and both keys of
  a live position exactly once (`ProofStructure.count_testKeyList_test_live`).
- **Unique partners.** Hence every `c`-ray of the test of a well-formed proof-structure is
  linked for `{±c}` to exactly one ray (`ProofStructure.test?_uniquePartners_withCuts`).
  Without cuts, this is `ProofStructure.test?_uniquePartners`.
- **H2 and Prop 5.9's instance of Lemma 5.2, without cuts.** With bounded support
  (`ProofStructure.test?_supportBelow`) and #201's renaming links, #202's condition gives H2
  for the tests of well-formed cut-free structures (`ProofStructure.test?_normalising`). So
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` have the same set of entries
  (`ProofStructure.test_vehicle_entries_of_wellFormed`), and `Φ ⊥₁ Ψ` holds exactly when
  `Ex(Φ) ⊥₁ Ψ` does, ⊥₁ read on the sets of entries
  (`ProofStructure.test_vehicle_oneEntry_iff_of_wellFormed`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for
well-formed proof-structures; Prop 5.7 and Prop 5.9 concern cut-free ones. The statements
are conditional on the test and the vehicle being constructed (`test? choices = some Φ`,
`testVehicle? = some Ψ`), which needs every atom to have an address: `WellFormed` alone does
not ensure that, since Def 4.1 does not exclude directed cycles of tensor and par links.
`WellFormed` is Def 4.1's structural premise only; no proof-net correctness (`CorrectMLL`,
`CorrectMIX`) or typing is assumed or concluded. The identity is of sets of entries, and
⊥_R, which also involves `Roots`, is not covered. With cuts, a cut star's rays are not
linked to the test's by renamings, and H2 and the identity come from absorbed links, in
`ProofStructureTestCuts`. Prop 5.9's other instance, Def 5.4's tests of a sequent beside
Prop 5.7's adapters, is in `SequentTestCorrespondence`; the readings that count classes, so
multiplicities, are in `ProofStructureTestClasses` and `SequentTestClasses`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Keys of the `c`-rays -/

open Classical in
/-- **The key of a `c`-ray** `±c.p_v(g·X)` of a test: its sign and its position `v`;
`none` for every other ray. -/
noncomputable def cKey (t : Term signature) : Option (Bool × Fin n) :=
  if h : ∃ (b : Bool) (v : Fin n), t = coloured b (located v gX) then
    some (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else none

theorem cKey_coloured (b : Bool) (v : Fin n) : cKey (coloured b (located v gX)) = some (b, v) := by
  unfold cKey
  split
  case isTrue h =>
    obtain ⟨hb, hv⟩ := coloured_located_inj (Classical.choose_spec (Classical.choose_spec h))
    exact congrArg some (Prod.ext hb.symm hv.symm)
  case isFalse h => exact absurd ⟨b, v, rfl⟩ h

theorem cKey_eq_some {t : Term signature} {κ : Bool × Fin n} (h : cKey t = some κ) :
    t = coloured κ.1 (located κ.2 gX) := by
  unfold cKey at h
  split at h
  case isFalse => simp at h
  case isTrue hex =>
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec (Classical.choose_spec hex)

/-- A `−t`-ray has no key. -/
theorem cKey_t (a : Term signature) : cKey (n := n) (colouredWith .t false a) = none := by
  unfold cKey
  split
  case isTrue h =>
    obtain ⟨b, v, h⟩ := h
    have h' := congrArg headSymbol h
    change 4 = 0 at h'
    exact absurd h' (by decide)
  case isFalse => rfl

/-- A plain ray has no key. -/
theorem cKey_plain {t : Term signature} (ht : PlainTerm t) : cKey (n := n) t = none := by
  unfold cKey
  split
  case isTrue h =>
    obtain ⟨b, v, rfl⟩ := h
    cases ht
  case isFalse => rfl

/-- **The keys of a star's rays**, in order. -/
noncomputable def keysOfStar (s : RawStar signature) : List (Bool × Fin n) :=
  (List.finRange s.1).filterMap (fun k => cKey (s.2 k))

/-- **The keys of a list of stars' rays**, star after star. -/
noncomputable def keyList (L : List (RawStar signature)) : List (Bool × Fin n) :=
  L.flatMap keysOfStar

theorem keysOfStar_unary (a : Term signature) :
    keysOfStar (n := n) (unaryStar a) = (cKey a).toList := by
  unfold keysOfStar unaryStar
  rw [show List.finRange 1 = [0] from rfl, List.filterMap_cons, List.filterMap_nil]
  cases cKey (n := n) a <;> rfl

theorem keysOfStar_binary (a b : Term signature) :
    keysOfStar (n := n) (binaryStar a b) = (cKey a).toList ++ (cKey b).toList := by
  unfold keysOfStar binaryStar
  rw [show List.finRange 2 = [0, 1] from rfl, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_nil]
  have h0 : (if ((0 : Fin 2) : Nat) = 0 then a else b) = a := rfl
  have h1 : (if ((1 : Fin 2) : Nat) = 0 then a else b) = b := rfl
  simp only [h0, h1]
  cases cKey (n := n) a <;> cases cKey (n := n) b <;> rfl

theorem keysOfStar_ternary (a b c : Term signature) :
    keysOfStar (n := n) (ternaryStar a b c) =
      (cKey a).toList ++ (cKey b).toList ++ (cKey c).toList := by
  unfold keysOfStar ternaryStar
  rw [show List.finRange 3 = [0, 1, 2] from rfl, List.filterMap_cons, List.filterMap_cons,
    List.filterMap_cons, List.filterMap_nil]
  have h0 : (if ((0 : Fin 3) : Nat) = 0 then a else if ((0 : Fin 3) : Nat) = 1 then b else c) =
    a := rfl
  have h1 : (if ((1 : Fin 3) : Nat) = 0 then a else if ((1 : Fin 3) : Nat) = 1 then b else c) =
    b := rfl
  have h2 : (if ((2 : Fin 3) : Nat) = 0 then a else if ((2 : Fin 3) : Nat) = 1 then b else c) =
    c := rfl
  simp only [h0, h1, h2]
  cases cKey (n := n) a <;> cases cKey (n := n) b <;> cases cKey (n := n) c <;> rfl

/-! ## Counting -/

/-- **Two different elements of a list without duplicates that satisfy `p` count at
least twice.** -/
theorem countP_ge_two {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → p a = true → p b = true →
      2 ≤ l.countP p
  | [], _, _, _, ha, _, _, _, _ => absurd ha (List.not_mem_nil)
  | x :: l, hnd, a, b, ha, hb, hab, hpa, hpb => by
      rw [List.nodup_cons] at hnd
      rw [List.countP_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · have := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
          simp only [hpa, ite_true]
          omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
          simp only [hpb, ite_true]
          omega
        · have := countP_ge_two hnd.2 ha' hb' hab hpa hpb
          omega

theorem count_pos_keysOfStar {s : RawStar signature} {k : Fin s.1} {κ : Bool × Fin n}
    (h : cKey (s.2 k) = some κ) : 0 < (keysOfStar s).count κ :=
  List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨k, List.mem_finRange k, h⟩)

/-- **Within a star, a key counted once is at one position.** -/
theorem keysOfStar_index_eq {s : RawStar signature} {k k' : Fin s.1} {κ : Bool × Fin n}
    (hle : (keysOfStar s).count κ ≤ 1) (hk : cKey (s.2 k) = some κ)
    (hk' : cKey (s.2 k') = some κ) : k = k' := by
  by_cases hkk : k = k'
  · exact hkk
  · have h2 := countP_ge_two (p := fun k => cKey (n := n) (s.2 k) == some κ)
      (List.nodup_finRange s.1) (List.mem_finRange k) (List.mem_finRange k') hkk
      (by simp [hk]) (by simp [hk'])
    unfold keysOfStar at hle
    rw [List.count_filterMap] at hle
    omega

theorem count_keyList (L : List (RawStar signature)) (κ : Bool × Fin n) :
    (keyList L).count κ = (L.map (fun st => (keysOfStar st).count κ)).sum := by
  unfold keyList
  rw [List.count_flatMap]
  rfl

/-- **In a constellation given by a list of stars, a key counted once is at one ray**:
two rays with that key are at one star and one position. -/
theorem ofList_key_unique {L : List (RawStar signature)} {κ : Bool × Fin n}
    (hle : (keyList L).count κ ≤ 1) {i j : Nat}
    (r : IndexedRay (RawConstellation.ofList L) i) (s : IndexedRay (RawConstellation.ofList L) j)
    (hr : cKey r.value = some κ) (hs : cKey s.value = some κ) :
    i = j ∧ r.index.val = s.index.val := by
  rw [count_keyList] at hle
  have hri : L[i]? = some ⟨r.count, r.star⟩ := r.found
  have hsj : L[j]? = some ⟨s.count, s.star⟩ := s.found
  have hr0 : 0 < (keysOfStar (n := n) ⟨r.count, r.star⟩).count κ :=
    count_pos_keysOfStar (s := ⟨r.count, r.star⟩) (k := r.index) hr
  have hs0 : 0 < (keysOfStar (n := n) ⟨s.count, s.star⟩).count κ :=
    count_pos_keysOfStar (s := ⟨s.count, s.star⟩) (k := s.index) hs
  have hij : i = j := by
    by_cases hij : i = j
    · exact hij
    · have := add_le_sum_map (g := fun st => (keysOfStar (n := n) st).count κ) hij hri hsj
      omega
  subst hij
  refine ⟨rfl, ?_⟩
  have hle1 := Nat.le_trans (le_sum_map_of_getElem?
    (g := fun st => (keysOfStar (n := n) st).count κ) hri) hle
  cases r with
  | mk nr str hr' kr =>
      cases s with
      | mk ns sts hs' ks =>
          have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
            Option.some.inj (hr'.symm.trans hs')
          cases hst
          exact congrArg Fin.val (keysOfStar_index_eq hle1 hr hs)

/-- **Every key of a list of stars is carried by a ray** of its constellation. -/
theorem ofList_key_exists {L : List (RawStar signature)} {κ : Bool × Fin n} (h : κ ∈ keyList L) :
    ∃ (j : Nat) (s : IndexedRay (RawConstellation.ofList L) j),
      s.value = coloured κ.1 (located κ.2 gX) := by
  obtain ⟨st, hst, hκ⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hκ
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hst
  exact ⟨j, ⟨st.1, st.2, hj, k⟩, cKey_eq_some hk⟩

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

/-! ## The stars of a test, by their keys -/

namespace ProofStructure

/-- **The stars of a test**, as `test?` lists them. -/
theorem test?_stars {p : ProofStructure n} {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) :
    choices.length = p.pars.length ∧ ∃ atoms : List (RawStar signature),
      (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? = some atoms ∧
      Φ = RawConstellation.ofList (atoms ++ p.tensors.map tensorTestStar ++
        (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ++
        p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar) := by
  unfold test? at h
  split at h
  case isFalse => simp at h
  case isTrue hlen =>
    refine ⟨hlen, ?_⟩
    cases hm : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? with
    | none => simp [hm] at h
    | some atoms =>
        simp only [hm, Option.map_some, Option.some.injEq] at h
        exact ⟨atoms, rfl, h.symm⟩

/-- **The stars of a test**, in `test?`'s order, given the atoms' stars. -/
def testStars (p : ProofStructure n) (choices : List Bool) (atoms : List (RawStar signature)) :
    List (RawStar signature) :=
  atoms ++ p.tensors.map tensorTestStar ++
    (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ++
    p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar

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

end ProofStructure

/-! ## Sums and counts -/

theorem count_map_true (v : Fin n) : ∀ ws : List (Fin n),
    (ws.map (fun w => (true, w))).count (true, v) = ws.count v
  | [] => rfl
  | w :: ws => by
      simp only [List.map_cons, List.count_cons, count_map_true v ws]
      by_cases h : w = v <;> simp [h]

theorem count_map_true_false (v : Fin n) : ∀ ws : List (Fin n),
    (ws.map (fun w => (true, w))).count (false, v) = 0
  | [] => rfl
  | w :: ws => by
      simp only [List.map_cons, List.count_cons, count_map_true_false v ws]
      simp

theorem sum_map_zero {α : Type} : ∀ l : List α, (l.map (fun _ => (0 : Nat))).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_map_zero l]

namespace ProofStructure

/-- The keys of a link's stars in a test, up to order, whichever way a par is
switched: its premises negative and its conclusion positive. -/
def linkKeys (l : BinaryLink n) : List (Bool × Fin n) :=
  [(false, l.left), (false, l.right), (true, l.principal)]

theorem count_linkKeys_true (l : BinaryLink n) (v : Fin n) :
    (linkKeys l).count (true, v) = if (l.principal == v) = true then 1 else 0 := by
  unfold linkKeys
  by_cases h : l.principal = v <;> simp [h]

theorem count_linkKeys_false (l : BinaryLink n) (v : Fin n) :
    (linkKeys l).count (false, v) =
      (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0) := by
  unfold linkKeys
  by_cases h1 : l.left = v <;> by_cases h2 : l.right = v <;> simp [h1, h2]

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

/-! ## What well-formedness gives -/

variable {p : ProofStructure n}

theorem live_of_introCount_pos (hwf : p.WellFormed = true) {v : Fin n}
    (h : 0 < p.introCount v) : v ∈ p.live := by
  obtain ⟨-, hax, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  rw [introCount_eq_sum] at h
  by_cases h1 : 0 < (p.axioms.map (endCount v)).sum
  · obtain ⟨e, he, hpos⟩ := exists_of_sum_pos h1
    rcases end_of_endCount_pos hpos with rfl | rfl
    · exact (hax e he).1
    · exact (hax e he).2
  · by_cases h2 : 0 < (p.tensors.map (principalCount v)).sum
    · obtain ⟨l, hl, hpos⟩ := exists_of_sum_pos h2
      exact eq_of_principalCount_pos hpos ▸ (hlk l (List.mem_append_left _ hl)).1
    · obtain ⟨l, hl, hpos⟩ := exists_of_sum_pos (f := principalCount v) (l := p.pars) (by omega)
      exact eq_of_principalCount_pos hpos ▸ (hlk l (List.mem_append_right _ hl)).1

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

/-- **A position used by a link is live** (Def 4.1), in a cut-free structure: the case
`p.cuts = []` of `live_of_useCount_pos_withCuts`. -/
theorem live_of_useCount_pos (hwf : p.WellFormed = true) (_hcut : p.cuts = []) {v : Fin n}
    (h : 0 < p.useCount v) : v ∈ p.live :=
  live_of_useCount_pos_withCuts hwf h

theorem count_conclusions (hwf : p.WellFormed = true) {v : Fin n} :
    p.conclusions.count v = if v ∈ p.live ∧ p.useCount v = 0 then 1 else 0 := by
  obtain ⟨hnd, -, -, -, -⟩ := (wellFormed_iff p).mp hwf
  unfold conclusions
  by_cases hv : v ∈ p.live ∧ p.useCount v = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hv h), List.count_filter (by simp [hv.2])]
    exact hnd.count_of_mem hv.1
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    apply List.count_eq_zero_of_not_mem
    intro hmem
    rw [List.mem_filter] at hmem
    exact hv ⟨hmem.1, by simpa using hmem.2⟩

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

/-! ## Unique partners -/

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
      CutTestRay (n := n) s.value := fun s => ofList_cutTestRay hL' s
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

/-- **Unique partners in a test** (#202's `RawConstellation.UniquePartners`), without cuts:
in a well-formed cut-free proof-structure, every `c`-ray `±c.p_v(g·X)` of a test is linked
for `{±c}` to exactly one ray, `∓c.p_v(g·X)`. The case `p.cuts = []` of
`test?_uniquePartners_withCuts`. -/
theorem test?_uniquePartners (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.UniquePartners selectC :=
  test?_uniquePartners_withCuts hwf h

/-! ## Bounded support, and normalisation of a cut-free test -/

/-- **A test has bounded support**: its stars are those of a list. -/
theorem test?_supportBelow {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : ∃ N, Φ.SupportBelow N := by
  obtain ⟨-, atoms, -, rfl⟩ := test?_stars h
  refine ⟨(testStars p choices atoms).length, fun i hi => Nat.lt_of_not_le fun hle => ?_⟩
  change ((testStars p choices atoms)[i]?).isSome = true at hi
  rw [List.getElem?_eq_none hle] at hi
  exact absurd hi (by decide)

/-- **H2 for a test** (`RawConstellation.Normalising`, #184): every star of the test of
a well-formed cut-free proof-structure lies in a correct saturated class for `{±c}`,
its component, by #202's `RawConstellation.UniquePartners.normalising`. -/
theorem test?_normalising (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.Normalising selectC :=
  let ⟨_, hN⟩ := test?_supportBelow h
  RawConstellation.UniquePartners.normalising hN (test?_uniquePartners hwf hcut h)
    (test?_renamingLinked hcut h)

/-! ## Prop 5.9's instance of Lemma 5.2, without the hypothesis H2 -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's identity for a test against its vehicle, as sets**, for a well-formed
cut-free proof-structure: #201's `test_vehicle_entries`, with H2 now proved
(`test?_normalising`). -/
theorem test_vehicle_entries_of_wellFormed (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT =
      rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT :=
  test_vehicle_entries hMGU hcut hΦ hΨ (test?_normalising hwf hcut hΦ)

/-- **So `Φ ⊥₁ Ψ` exactly when `Ex(Φ) ⊥₁ Ψ`**, ⊥₁ read on the sets of entries, for a
well-formed cut-free proof-structure. -/
theorem test_vehicle_oneEntry_iff_of_wellFormed (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) :
    SingleEntry (rayInjectiveExecutionEntries hMGU
        ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ) selectCT) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectCT) :=
  test_vehicle_oneEntry_iff hMGU hcut hΦ hΨ (test?_normalising hwf hcut hΦ)

end ProofStructure

end TranscendentalSyntax.MLL
