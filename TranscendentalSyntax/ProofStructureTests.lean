import TranscendentalSyntax.PartialExecutionUnion
import TranscendentalSyntax.ProofStructureVehicle

/-!
# The tests of a proof-structure

ES2022 §4.3: the translation of a correctness hypergraph into a constellation, the
**test** `Φ_S^{test(ϕ)}` of a switching `ϕ` (Def 4.27), and the vehicle `+t.Φ^ax_S`
it faces, the vehicle of Def 4.17 coloured `t` by Def 4.16's full colouration
(`ProofStructure.vehicleWith?`). Two colours are used (§4.3): `c`, for computation,
inside the test, and `t`, for testing, between the test and the vehicle. The
constant `g` keeps the test's terms apart from the vehicle's, so that the cut stars
`[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]` link to the test's rays `+c.p_v(g·X)` as to the
vehicle's `+c.p_v(X)`.

**The test** (`ProofStructure.test?`) has, for a switching given as exactly one
choice per par link (`true` for the right premise, as in `ProofStructure.switching`;
any other number of choices gives `none`, `ProofStructure.test?_eq_none_of_length_ne`):
- for each atom `v`, the star `[−t.addr_S(v, X), +c.p_v(g·X)]`
  (`ProofStructure.atomTestStar?`), when `v` has an address;
- for each tensor link `v = u ⊗ w`, the star `[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]`
  (`ProofStructure.tensorTestStar`);
- for each par link `v = u ⅋ w`, the stars `[−c.p_u(g·X), +c.p_v(g·X)] + [−c.p_w(g·X)]`
  switched left (`⅋L`), and `[−c.p_u(g·X)] + [−c.p_w(g·X), +c.p_v(g·X)]` switched
  right (`⅋R`) (`ProofStructure.parTestStars`);
- for each conclusion `v` of `S`, the star `[−c.p_v(g·X), p_v(X)]`
  (`ProofStructure.conclusionTestStar`), with `p_v(X)` uncoloured;
- for each cut, the cut star of the vehicle's translation, `[−c.p_{e⃖}(X), −c.p_{e⃗}(X)]`
  (`ProofStructure.cutStar`).

Def 4.27 translates each *vertex* `v`, by the hyperedge whose conclusion it is,
adding a star for each conclusion of `S` and each cut. The stars here are listed
by *links* instead, which the proof of Lemma 4.28 notes is equivalent: the atoms
in the order of the axioms, each axiom's two ends in turn, then the tensor links,
the par links (each giving two stars), the conclusions and the cuts. In a
well-formed structure each live position is the conclusion of exactly one link,
so the two listings should differ only by reindexing; that is not proved here.
Def 4.27 writes `out(e) = {u, w}`
for the two premises of a tensor or par link; Def 4.23 and the proof of Lemma 4.28
make the premises `in(e)`, which is how `u` and `w` are read here. The address
ray `−addr_S(v, X)` is coloured `−t`, as the proof of Prop 5.7 writes it
(`[−t.p_v(t), +c.q_w(x)]`); Figure 29 prints its second atom star with `+t`, read
here as a misprint for `−t`.

**Facts.** Every ray of the test and of the vehicle is objective (thesis §48.7;
`ProofStructure.test?_objective`, `ProofStructure.vehicleWith?_objective`). The
selections `{±c}` and `{±t}` (`selectC`, `selectT`) are closed under `op` and
disjoint. No ray of `+t.Φ^ax_S` has a colour in `{±c}`
(`ProofStructure.testVehicle?_noSelectedRay`). Every `t`-ray of the test is
negative, so nothing links inside the test for `t`, and `{±c} ∪ {±t}` and `{±c}`
give the same links on it (`ProofStructure.test?_sameLinks`).

Not here: H1′ (`RawConstellation.RenamesSelected`) and H2 for the test and `{±c}`,
and through them Prop 5.9's instance of Lemma 5.2, the next steps on #135; Def
5.4's tests of a sequent and Prop 5.7's adapters; Lemma 4.28 and Thm 4.31.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-- The constant `g` (ES2022 §4.3, symbol `5`). -/
def gTerm : Term signature := .app (.plain 5) Fin.elim0

/-- `g · X`. -/
def gX : Term signature := dot gTerm X

/-- The star `[t]`. -/
def unaryStar (t : Term signature) : RawStar signature := ⟨1, fun _ => t⟩

/-- The star `[t, u, w]`. -/
def ternaryStar (t u w : Term signature) : RawStar signature :=
  ⟨3, fun i => if i.val = 0 then t else if i.val = 1 then u else w⟩

namespace ProofStructure

/-- **The star of an atom `v`** (ES2022 Def 4.27, the axiom case):
`[−t.addr_S(v, X), +c.p_v(g·X)]`, when `v` has an address. -/
def atomTestStar? (p : ProofStructure n) (v : Fin n) : Option (RawStar signature) := do
  let (c, π) ← p.address? v
  pure (binaryStar (colouredWith .t false (located c (pathTerm π)))
    (colouredWith .c true (located v gX)))

/-- **The star of a tensor link** `v = u ⊗ w` (Def 4.27):
`[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]`. -/
def tensorTestStar (l : BinaryLink n) : RawStar signature :=
  ternaryStar (coloured false (located l.left gX)) (coloured false (located l.right gX))
    (coloured true (located l.principal gX))

/-- **The stars of a par link** `v = u ⅋ w` (Def 4.27), switched to its right
premise when `right` (`⅋R`: `[−c.p_u(g·X)] + [−c.p_w(g·X), +c.p_v(g·X)]`) and to its
left one otherwise (`⅋L`: `[−c.p_u(g·X), +c.p_v(g·X)] + [−c.p_w(g·X)]`). -/
def parTestStars (l : BinaryLink n) (right : Bool) : List (RawStar signature) :=
  if right then
    [unaryStar (coloured false (located l.left gX)),
      binaryStar (coloured false (located l.right gX)) (coloured true (located l.principal gX))]
  else
    [binaryStar (coloured false (located l.left gX)) (coloured true (located l.principal gX)),
      unaryStar (coloured false (located l.right gX))]

/-- **The star of a conclusion `v`** (Def 4.27): `[−c.p_v(g·X), p_v(X)]`. -/
def conclusionTestStar (v : Fin n) : RawStar signature :=
  binaryStar (coloured false (located v gX)) (located v X)

/-- **The test** `Φ_S^{test(ϕ)}` of a switching (ES2022 Def 4.27), given as exactly
one choice per par link, `true` for the right premise, as in `switching`: the
atoms' stars, in the order of the axioms, then the tensor links', the par links',
the conclusions' and the cuts', when every atom has an address. With fewer or more
choices than par links it is `none`, rather than a test with par stars missing. -/
def test? (p : ProofStructure n) (choices : List Bool) : Option (RawConstellation signature) :=
  if choices.length = p.pars.length then
    ((p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar?).map fun atoms =>
      RawConstellation.ofList (atoms ++ p.tensors.map tensorTestStar ++
        (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ++
        p.conclusions.map conclusionTestStar ++ p.cuts.map cutStar)
  else none

/-- **A test needs exactly one choice per par link.** -/
theorem test?_eq_none_of_length_ne {p : ProofStructure n} {choices : List Bool}
    (h : choices.length ≠ p.pars.length) : p.test? choices = none := by
  unfold test?
  simp [h]

/-- **The vehicle the tests face**, `+t.Φ^ax_S` (ES2022 §4.3; Def 4.17 with Def
4.16's full colouration by `t`). -/
def testVehicle? (p : ProofStructure n) : Option (RawConstellation signature) :=
  p.vehicleWith? .t

end ProofStructure

/-! ## The two selections -/

/-- The colour `c`, with either polarity. -/
def selectC : Bool → Nat → Prop := fun _ f => f = Colour.c.symbol

/-- The colour `t`, with either polarity. -/
def selectT : Bool → Nat → Prop := fun _ f => f = Colour.t.symbol

theorem selectC_opClosed : OpClosed selectC := fun _ _ h => h

theorem selectT_opClosed : OpClosed selectT := fun _ _ h => h

/-- **The two selections are disjoint.** -/
theorem selectC_selectT_disjoint : ∀ p f, selectC p f → ¬ selectT p f := by
  intro _ f hc ht
  change f = 0 at hc
  change f = 4 at ht
  omega

/-! ## Plain terms -/

theorem plainTerm_X : PlainTerm X := .var 0

theorem plainTerm_gTerm : PlainTerm gTerm := .app 5 _ fun i => Fin.elim0 i

theorem plainTerm_dot {t u : Term signature} (ht : PlainTerm t) (hu : PlainTerm u) :
    PlainTerm (dot t u) :=
  .app 1 _ fun i => by
    by_cases h : i.val = 0
    · simp only [h, ite_true]
      exact ht
    · simp only [h, ite_false]
      exact hu

theorem plainTerm_gX : PlainTerm gX := plainTerm_dot plainTerm_gTerm plainTerm_X

theorem plainTerm_branchTerm (b : Branch) : PlainTerm (branchTerm b) := by
  cases b
  · exact .app 2 _ fun i => Fin.elim0 i
  · exact .app 3 _ fun i => Fin.elim0 i

theorem plainTerm_pathTerm : ∀ π : List Branch, PlainTerm (pathTerm π)
  | [] => plainTerm_X
  | b :: bs => plainTerm_dot (plainTerm_branchTerm b) (plainTerm_pathTerm bs)

theorem plainTerm_located (v : Fin n) {t : Term signature} (ht : PlainTerm t) :
    PlainTerm (located v t) :=
  .app _ _ fun _ => ht

/-! ## The rays of a test -/

/-- **A ray of a test** (Def 4.27): `−t` or `±c` applied to a plain term, or a
plain term. -/
def TestRay (r : Term signature) : Prop :=
  (∃ a, PlainTerm a ∧ r = colouredWith .t false a) ∨
    (∃ b a, PlainTerm a ∧ r = colouredWith .c b a) ∨ PlainTerm r

/-- **A ray of a test is objective**: a colour applied to a plain term, or plain. -/
theorem TestRay.objective {r : Term signature} (h : TestRay r) : ObjectiveRay r := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨b, a, ha, rfl⟩ | h
  · exact Or.inr ⟨false, Colour.t.symbol, Colour.colourable .t, fun _ => a, rfl, fun _ => ha⟩
  · exact Or.inr ⟨b, Colour.c.symbol, Colour.colourable .c, fun _ => a, rfl, fun _ => ha⟩
  · exact Or.inl h

/-- The head of a coloured ray, renamed and substituted, against that of an opposite
one. -/
private theorem colouredWith_heads {k k' : Colour} {b b' : Bool} {a a' : Term signature}
    {θ : Nat → Term signature} {ρ ρ' : Nat → Nat}
    (h : Term.subst θ (Term.rename ρ (colouredWith k b a)) =
      Term.subst θ (Term.opposite (Term.rename ρ' (colouredWith k' b' a')))) :
    b = !b' ∧ k = k' := by
  change Term.app (.colour b k.symbol k.colourable) _ =
    Term.app (.colour (!b') k'.symbol k'.colourable) _ at h
  injection h with hhead
  injection hhead with hb hk
  refine ⟨hb, ?_⟩
  cases k <;> cases k' <;> first | rfl | (simp [Colour.symbol] at hk)

/-- **On rays of tests, a link for `{±c} ∪ {±t}` is a link for `{±c}`**: a `t`-ray
of a test is negative, and a link would need it opposite a positive `t`-ray. -/
theorem TestRay.dual_selectC {r s : Term signature} (hr : TestRay r) (hs : TestRay s)
    (h : Dual (fun p f => selectC p f ∨ selectT p f) r s) : Dual selectC r s := by
  obtain ⟨hr', hs', θ, hθ⟩ := h
  rcases hr with ⟨a, _, rfl⟩ | ⟨b, a, ha, rfl⟩ | hpr
  · rcases hs with ⟨a', _, rfl⟩ | ⟨b', a', _, rfl⟩ | hps
    · exact absurd (colouredWith_heads hθ).1 (by decide)
    · exact absurd (colouredWith_heads hθ).2 (by decide)
    · exact absurd hs' (PlainTerm.not_hasSelectedColour hps)
  · rcases hs with ⟨a', _, rfl⟩ | ⟨b', a', ha', rfl⟩ | hps
    · exact absurd (colouredWith_heads hθ).2 (by decide)
    · exact ⟨Or.inl rfl, Or.inl rfl, θ, hθ⟩
    · exact absurd hs' (PlainTerm.not_hasSelectedColour hps)
  · exact absurd hr' (PlainTerm.not_hasSelectedColour hpr)

/-! ## Constellations of lists of stars -/

/-- A ray of a constellation given by a list of stars is a ray of one of them. -/
theorem RawConstellation.ofList_ray {σ : Signature} {L : List (RawStar σ)} {i : Nat}
    (r : IndexedRay (RawConstellation.ofList L) i) : ∃ s ∈ L, ∃ k, r.value = s.2 k :=
  ⟨⟨r.count, r.star⟩, List.mem_of_getElem? r.found, r.index, rfl⟩

/-- What `List.mapM` returns in `Option` comes from the list, entry by entry. -/
theorem List.exists_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {L' : List β}, L.mapM f = some L' → ∀ b ∈ L', ∃ a ∈ L, f a = some b
  | [], L', h, b, hb => by
      simp only [List.mapM_nil] at h
      cases h
      cases hb
  | a :: as, L', h, b, hb => by
      rw [List.mapM_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b₀ =>
          cases hrest : as.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b₀ :: bs = L' := by simpa [hfa, hrest] using h
              subst h'
              rcases List.mem_cons.mp hb with rfl | hb
              · exact ⟨a, List.mem_cons_self .., hfa⟩
              · obtain ⟨a', ha', hfa'⟩ := List.exists_of_mapM_eq_some hrest b hb
                exact ⟨a', List.mem_cons_of_mem _ ha', hfa'⟩

/-! ## The stars of a test -/

/-- **A star of a test**: every ray is a ray of a test. -/
def TestStar (s : RawStar signature) : Prop := ∀ k, TestRay (s.2 k)

theorem testStar_binary {t u : Term signature} (ht : TestRay t) (hu : TestRay u) :
    TestStar (binaryStar t u) := by
  intro k
  change TestRay (if k.val = 0 then t else u)
  by_cases h : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h]
    exact hu

theorem testStar_unary {t : Term signature} (ht : TestRay t) : TestStar (unaryStar t) :=
  fun _ => ht

theorem testStar_ternary {t u w : Term signature} (ht : TestRay t) (hu : TestRay u)
    (hw : TestRay w) : TestStar (ternaryStar t u w) := by
  intro k
  change TestRay (if k.val = 0 then t else if k.val = 1 then u else w)
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h']
    exact ht
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0]
    by_cases h1 : k.val = 1
    · rw [ite_eq_left_iff.mpr fun h' => absurd h1 h']
      exact hu
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1]
      exact hw

/-- `±c.p_v(t)` with `t` plain is a ray of a test. -/
theorem testRay_c (b : Bool) (v : Fin n) {t : Term signature} (ht : PlainTerm t) :
    TestRay (coloured b (located v t)) :=
  Or.inr (Or.inl ⟨b, _, plainTerm_located v ht, rfl⟩)

namespace ProofStructure

theorem atomTestStar?_testStar {p : ProofStructure n} {v : Fin n} {s : RawStar signature}
    (h : p.atomTestStar? v = some s) : TestStar s := by
  unfold atomTestStar? at h
  cases ha : p.address? v with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
          (colouredWith .c true (located v gX)) = s := by simpa [ha] using h
      subst h'
      exact testStar_binary
        (Or.inl ⟨_, plainTerm_located c (plainTerm_pathTerm π), rfl⟩)
        (testRay_c true v plainTerm_gX)

theorem tensorTestStar_testStar (l : BinaryLink n) : TestStar (tensorTestStar l) :=
  testStar_ternary (testRay_c false _ plainTerm_gX) (testRay_c false _ plainTerm_gX)
    (testRay_c true _ plainTerm_gX)

theorem parTestStars_testStar (l : BinaryLink n) (right : Bool) :
    ∀ s ∈ parTestStars l right, TestStar s := by
  intro s hs
  unfold parTestStars at hs
  cases right
  · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact testStar_binary (testRay_c false _ plainTerm_gX) (testRay_c true _ plainTerm_gX)
    · exact testStar_unary (testRay_c false _ plainTerm_gX)
  · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact testStar_unary (testRay_c false _ plainTerm_gX)
    · exact testStar_binary (testRay_c false _ plainTerm_gX) (testRay_c true _ plainTerm_gX)

theorem conclusionTestStar_testStar (v : Fin n) : TestStar (conclusionTestStar v) :=
  testStar_binary (testRay_c false v plainTerm_gX)
    (Or.inr (Or.inr (plainTerm_located v plainTerm_X)))

theorem cutStar_testStar (e : Edge n) : TestStar (cutStar e) :=
  testStar_binary (testRay_c false _ plainTerm_X) (testRay_c false _ plainTerm_X)

/-- **Every star of a test is a star of a test**: its rays are `−t` or `±c` applied
to plain terms, or plain. -/
theorem test?_testStar {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧ ∀ s ∈ L, TestStar s := by
  unfold test? at h
  split at h
  case isFalse => simp at h
  cases hm : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.atomTestStar? with
  | none => simp [hm] at h
  | some atoms =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      refine ⟨_, h.symm, fun s hs => ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hs
      rcases hs with (((hs | ⟨l, -, rfl⟩) | ⟨lc, -, hs⟩) | ⟨v, -, rfl⟩) | ⟨e, -, rfl⟩
      · obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hm s hs
        exact atomTestStar?_testStar hv
      · exact tensorTestStar_testStar l
      · exact parTestStars_testStar lc.1 lc.2 s hs
      · exact conclusionTestStar_testStar v
      · exact cutStar_testStar e

/-- **Every ray of a test is objective.** -/
theorem test?_objective {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) : Φ.Objective := by
  obtain ⟨L, rfl, hL⟩ := test?_testStar h
  intro i r
  obtain ⟨s, hs, k, hk⟩ := RawConstellation.ofList_ray r
  rw [hk]
  exact (hL s hs k).objective

/-- **Inside a test, `{±c} ∪ {±t}` and `{±c}` give the same links**: every `t`-ray of
a test is negative, so nothing links inside it for `t`. -/
theorem test?_sameLinks {p : ProofStructure n} {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.SameLinks (fun b f => selectC b f ∨ selectT b f) selectC := by
  obtain ⟨L, rfl, hL⟩ := test?_testStar h
  intro i j r s
  obtain ⟨sr, hsr, kr, hkr⟩ := RawConstellation.ofList_ray r
  obtain ⟨ss, hss, ks, hks⟩ := RawConstellation.ofList_ray s
  rw [hkr, hks]
  exact ⟨TestRay.dual_selectC (hL sr hsr kr) (hL ss hss ks),
    Dual.mono fun _ _ h => Or.inl h⟩

/-! ## The vehicle the tests face -/

/-- The star of an axiom coloured `k` has rays `+k` applied to plain terms. -/
theorem axiomStarWith?_rays {k : Colour} {p : ProofStructure n} {e : Edge n}
    {s : RawStar signature} (h : p.axiomStarWith? k e = some s) :
    ∀ j, ∃ a, PlainTerm a ∧ s.2 j = colouredWith k true a := by
  unfold axiomStarWith? at h
  cases h₁ : p.address? e.1 with
  | none => simp [h₁] at h
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => simp [h₁, h₂] at h
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          have h' : binaryStar (colouredWith k true (located c₁ (pathTerm π₁)))
              (colouredWith k true (located c₂ (pathTerm π₂))) = s := by simpa [h₁, h₂] using h
          subst h'
          intro j
          change ∃ a, PlainTerm a ∧
            (if j.val = 0 then colouredWith k true (located c₁ (pathTerm π₁))
              else colouredWith k true (located c₂ (pathTerm π₂))) = colouredWith k true a
          by_cases hj : j.val = 0
          · rw [ite_eq_left_iff.mpr fun h' => absurd hj h']
            exact ⟨_, plainTerm_located c₁ (plainTerm_pathTerm π₁), rfl⟩
          · rw [ite_eq_right_iff.mpr fun h' => absurd h' hj]
            exact ⟨_, plainTerm_located c₂ (plainTerm_pathTerm π₂), rfl⟩

/-- The vehicle coloured `k` has only rays `+k` applied to plain terms. -/
theorem vehicleWith?_rays {k : Colour} {p : ProofStructure n} {Φ : RawConstellation signature}
    (h : p.vehicleWith? k = some Φ) :
    ∀ {i : Nat} (r : IndexedRay Φ i), ∃ a, PlainTerm a ∧ r.value = colouredWith k true a := by
  unfold vehicleWith? at h
  cases hm : p.axioms.mapM (p.axiomStarWith? k) with
  | none => simp [hm] at h
  | some L =>
      simp only [hm, Option.map_some, Option.some.injEq] at h
      subst h
      intro i r
      obtain ⟨s, hs, j, hj⟩ := RawConstellation.ofList_ray r
      obtain ⟨e, -, he⟩ := List.exists_of_mapM_eq_some hm s hs
      rw [hj]
      exact axiomStarWith?_rays he j

/-- **Every ray of the vehicle is objective**, whatever its colour. -/
theorem vehicleWith?_objective {k : Colour} {p : ProofStructure n}
    {Φ : RawConstellation signature} (h : p.vehicleWith? k = some Φ) : Φ.Objective := by
  intro i r
  obtain ⟨a, ha, hr⟩ := vehicleWith?_rays h r
  rw [hr]
  exact Or.inr ⟨true, k.symbol, k.colourable, fun _ => a, rfl, fun _ => ha⟩

/-- **No ray of `+t.Φ^ax_S` has a colour in `{±c}`**: the vehicle the tests face
links to them only through `t`. -/
theorem testVehicle?_noSelectedRay {p : ProofStructure n} {Φ : RawConstellation signature}
    (h : p.testVehicle? = some Φ) : Φ.NoSelectedRay selectC := by
  intro j s hs
  obtain ⟨a, ha, hr⟩ := vehicleWith?_rays h s
  rw [hr] at hs
  rcases hs with hc | ⟨_, hi⟩
  · change Colour.t.symbol = Colour.c.symbol at hc
    exact absurd hc (by decide)
  · exact PlainTerm.not_hasSelectedColour ha hi

end ProofStructure

end TranscendentalSyntax.MLL
